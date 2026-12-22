use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    Const(i128),
    Var(String),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Div(Box<Term>, Box<Term>),
    Mod(Box<Term>, Box<Term>),
    BitAnd(Box<Term>, Box<Term>),
    BitOr(Box<Term>, Box<Term>),
    BitXor(Box<Term>, Box<Term>),
    Shl(Box<Term>, Box<Term>),
    Shr(Box<Term>, Box<Term>),
    Neg(Box<Term>),
}

impl Term {
    pub fn add(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Const(x), Term::Const(y)) => {
                if let Some(z) = x.checked_add(y) {
                    Term::Const(z)
                } else {
                    Term::Add(Box::new(Term::Const(x)), Box::new(Term::Const(y)))
                }
            }
            (Term::Const(0), b) => b,
            (a, Term::Const(0)) => a,
            (a, b) => Term::Add(Box::new(a), Box::new(b)),
        }
    }

    pub fn sub(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Const(x), Term::Const(y)) => {
                if let Some(z) = x.checked_sub(y) {
                    Term::Const(z)
                } else {
                    Term::Sub(Box::new(Term::Const(x)), Box::new(Term::Const(y)))
                }
            }
            (a, Term::Const(0)) => a,
            (a, b) => Term::Sub(Box::new(a), Box::new(b)),
        }
    }

    pub fn mul(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Const(x), Term::Const(y)) => {
                if let Some(z) = x.checked_mul(y) {
                    Term::Const(z)
                } else {
                    Term::Mul(Box::new(Term::Const(x)), Box::new(Term::Const(y)))
                }
            }
            (Term::Const(0), _) | (_, Term::Const(0)) => Term::Const(0),
            (Term::Const(1), b) => b,
            (a, Term::Const(1)) => a,
            (a, b) => Term::Mul(Box::new(a), Box::new(b)),
        }
    }

    pub fn neg(a: Term) -> Term {
        match a {
            Term::Const(x) => x
                .checked_neg()
                .map(Term::Const)
                .unwrap_or_else(|| Term::Neg(Box::new(Term::Const(x)))),
            Term::Neg(inner) => *inner,
            other => Term::Neg(Box::new(other)),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Const(n) => write!(f, "{}", n),
            Term::Var(s) => write!(f, "{}", s),
            Term::Add(a, b) => write!(f, "({} + {})", a, b),
            Term::Sub(a, b) => write!(f, "({} - {})", a, b),
            Term::Mul(a, b) => write!(f, "({} * {})", a, b),
            Term::Div(a, b) => write!(f, "({} / {})", a, b),
            Term::Mod(a, b) => write!(f, "({} % {})", a, b),
            Term::BitAnd(a, b) => write!(f, "({} & {})", a, b),
            Term::BitOr(a, b) => write!(f, "({} | {})", a, b),
            Term::BitXor(a, b) => write!(f, "({} ^ {})", a, b),
            Term::Shl(a, b) => write!(f, "({} << {})", a, b),
            Term::Shr(a, b) => write!(f, "({} >> {})", a, b),
            Term::Neg(a) => write!(f, "(-{})", a),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub fn negate(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Ne,
            CmpOp::Ne => CmpOp::Eq,
            CmpOp::Lt => CmpOp::Ge,
            CmpOp::Le => CmpOp::Gt,
            CmpOp::Gt => CmpOp::Le,
            CmpOp::Ge => CmpOp::Lt,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Formula {
    True,
    False,
    BoolVar(String),
    Cmp(CmpOp, Term, Term),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<Formula>, Box<Formula>),
}

impl Formula {
    pub fn and(items: Vec<Formula>) -> Formula {
        let mut flat = Vec::new();
        for f in items {
            match f {
                Formula::False => return Formula::False,
                Formula::True => {}
                Formula::And(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => Formula::True,
            1 => flat.pop().unwrap(),
            _ => Formula::And(flat),
        }
    }

    pub fn or(items: Vec<Formula>) -> Formula {
        let mut flat = Vec::new();
        for f in items {
            match f {
                Formula::True => return Formula::True,
                Formula::False => {}
                Formula::Or(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => Formula::False,
            1 => flat.pop().unwrap(),
            _ => Formula::Or(flat),
        }
    }

    pub fn not(f: Formula) -> Formula {
        match f {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::Not(inner) => *inner,
            Formula::Cmp(op, a, b) => Formula::Cmp(op.negate(), a, b),
            other => Formula::Not(Box::new(other)),
        }
    }

    pub fn implies(a: Formula, b: Formula) -> Formula {
        Formula::or(vec![Formula::not(a), b])
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SatResult {
    Unsat,
    Sat,
    Unknown,
}

/// Linear expression: `constant + sum(coeff_i * var_i)`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct LinExpr {
    constant: i128,
    coeffs: BTreeMap<String, i128>,
}

impl LinExpr {
    fn from_const(c: i128) -> Self {
        Self {
            constant: c,
            coeffs: BTreeMap::new(),
        }
    }

    fn from_var(v: String) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(v, 1);
        Self {
            constant: 0,
            coeffs,
        }
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let mut coeffs = self.coeffs.clone();
        for (k, &v) in &other.coeffs {
            let entry = coeffs.entry(k.clone()).or_insert(0);
            *entry = entry.checked_add(v)?;
            if *entry == 0 {
                coeffs.remove(k);
            }
        }
        Some(Self {
            constant: self.constant.checked_add(other.constant)?,
            coeffs,
        })
    }

    fn scale(&self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::from_const(0));
        }
        let mut coeffs = BTreeMap::new();
        for (k, &v) in &self.coeffs {
            coeffs.insert(k.clone(), v.checked_mul(factor)?);
        }
        Some(Self {
            constant: self.constant.checked_mul(factor)?,
            coeffs,
        })
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.scale(-1)?)
    }

    /// Tighten integer inequality `self <= 0` by dividing by gcd of coefficients.
    fn tighten_le(&self) -> Self {
        if self.coeffs.is_empty() {
            return self.clone();
        }
        let mut g: i128 = 0;
        for &c in self.coeffs.values() {
            g = gcd_i128(g, c.unsigned_abs());
        }
        if g <= 1 {
            return self.clone();
        }
        let mut coeffs = BTreeMap::new();
        for (k, &c) in &self.coeffs {
            coeffs.insert(k.clone(), c / g);
        }
        let k = ceil_div(self.constant, g);
        Self { constant: k, coeffs }
    }

    /// Substitute `var` with `replacement` (given `var == replacement`).
    fn substitute(&self, var: &str, replacement: &LinExpr) -> Option<Self> {
        let Some(&c) = self.coeffs.get(var) else {
            return Some(self.clone());
        };
        let mut base = self.clone();
        base.coeffs.remove(var);
        base.add(&replacement.scale(c)?)
    }
}

fn gcd_i128(a: i128, b: u128) -> i128 {
    let mut x = a.unsigned_abs();
    let mut y = b;
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    x as i128
}

/// Exact integer ceiling division for `g > 0`.
fn ceil_div(k: i128, g: i128) -> i128 {
    debug_assert!(g > 0);
    if k >= 0 {
        (k + (g - 1)) / g
    } else {
        k / g
    }
}

fn floor_div(k: i128, g: i128) -> i128 {
    debug_assert!(g > 0);
    if k >= 0 {
        k / g
    } else {
        (k - (g - 1)) / g
    }
}

#[derive(Debug, Clone)]
enum NonLinRelation {
    Mul(String, Term, Term),
    Div(String, Term, Term),
    Mod(String, Term, Term),
    BitAnd(String, Term, Term),
    BitOr(String, Term, Term),
    BitXor(String, Term, Term),
    Shl(String, Term, Term),
    Shr(String, Term, Term),
}

fn const_shift_amt(t: &Term) -> Option<u32> {
    match t {
        Term::Const(c) if *c >= 0 && *c <= 62 => Some(*c as u32),
        _ => None,
    }
}

fn bit_mask_upper(v: i128) -> Option<i128> {
    if v <= 0 {
        return Some(0);
    }
    let bits = 128 - (v as u128).leading_zeros();
    if bits >= 126 {
        return None;
    }
    Some((1i128 << bits) - 1)
}

/// Convert a `Term` to a `LinExpr`, abstracting non-linear subterms as fresh variables
/// and recording their relationships for interval/monotonicity lemmas.
fn linearize_term(term: &Term, nl_rels: &mut Vec<NonLinRelation>) -> LinExpr {
    match term {
        Term::Const(c) => LinExpr::from_const(*c),
        Term::Var(v) => LinExpr::from_var(v.clone()),
        Term::Neg(inner) => {
            let l = linearize_term(inner, nl_rels);
            l.scale(-1).unwrap_or_else(|| LinExpr::from_var(format!("nl#({})", term)))
        }
        Term::Add(a, b) => {
            let la = linearize_term(a, nl_rels);
            let lb = linearize_term(b, nl_rels);
            la.add(&lb).unwrap_or_else(|| LinExpr::from_var(format!("nl#({})", term)))
        }
        Term::Sub(a, b) => {
            let la = linearize_term(a, nl_rels);
            let lb = linearize_term(b, nl_rels);
            la.sub(&lb).unwrap_or_else(|| LinExpr::from_var(format!("nl#({})", term)))
        }
        Term::Mul(a, b) => {
            let la = linearize_term(a, nl_rels);
            let lb = linearize_term(b, nl_rels);
            if la.coeffs.is_empty() {
                if let Some(scaled) = lb.scale(la.constant) {
                    return scaled;
                }
            }
            if lb.coeffs.is_empty() {
                if let Some(scaled) = la.scale(lb.constant) {
                    return scaled;
                }
            }
            let name = format!("nl#mul({},{})", a, b);
            nl_rels.push(NonLinRelation::Mul(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::Div(a, b) => {
            let name = format!("nl#div({},{})", a, b);
            nl_rels.push(NonLinRelation::Div(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::Mod(a, b) => {
            let name = format!("nl#mod({},{})", a, b);
            nl_rels.push(NonLinRelation::Mod(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::Shl(a, b) => {
            if let Some(k) = const_shift_amt(b) {
                let la = linearize_term(a, nl_rels);
                if let Some(scaled) = la.scale(1i128 << k) {
                    return scaled;
                }
            }
            let name = format!("nl#shl({},{})", a, b);
            nl_rels.push(NonLinRelation::Shl(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::Shr(a, b) => {
            if let Some(k) = const_shift_amt(b) {
                let divisor = Term::Const(1i128 << k);
                let name = format!("nl#div({},{})", a, divisor);
                nl_rels.push(NonLinRelation::Div(name.clone(), (**a).clone(), divisor));
                return LinExpr::from_var(name);
            }
            let name = format!("nl#shr({},{})", a, b);
            nl_rels.push(NonLinRelation::Shr(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::BitAnd(a, b) => {
            let name = format!("nl#and({},{})", a, b);
            nl_rels.push(NonLinRelation::BitAnd(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::BitOr(a, b) => {
            let name = format!("nl#or({},{})", a, b);
            nl_rels.push(NonLinRelation::BitOr(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
        Term::BitXor(a, b) => {
            let name = format!("nl#xor({},{})", a, b);
            nl_rels.push(NonLinRelation::BitXor(name.clone(), (**a).clone(), (**b).clone()));
            LinExpr::from_var(name)
        }
    }
}

/// Convert formula to Negation Normal Form (no `Not` above `And`/`Or`/`Implies`/`Cmp`).
fn to_nnf(f: &Formula) -> Formula {
    match f {
        Formula::True => Formula::True,
        Formula::False => Formula::False,
        Formula::BoolVar(s) => Formula::BoolVar(s.clone()),
        Formula::Cmp(op, a, b) => {
            if *op == CmpOp::Ne {
                Formula::or(vec![
                    Formula::Cmp(CmpOp::Lt, a.clone(), b.clone()),
                    Formula::Cmp(CmpOp::Gt, a.clone(), b.clone()),
                ])
            } else {
                Formula::Cmp(*op, a.clone(), b.clone())
            }
        }
        Formula::Implies(a, b) => to_nnf(&Formula::or(vec![Formula::not((**a).clone()), (**b).clone()])),
        Formula::And(items) => Formula::and(items.iter().map(to_nnf).collect()),
        Formula::Or(items) => Formula::or(items.iter().map(to_nnf).collect()),
        Formula::Not(inner) => match inner.as_ref() {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::BoolVar(s) => Formula::Not(Box::new(Formula::BoolVar(s.clone()))),
            Formula::Not(x) => to_nnf(x),
            Formula::Cmp(op, a, b) => to_nnf(&Formula::Cmp(op.negate(), a.clone(), b.clone())),
            Formula::And(items) => {
                Formula::or(items.iter().map(|x| to_nnf(&Formula::not(x.clone()))).collect())
            }
            Formula::Or(items) => {
                Formula::and(items.iter().map(|x| to_nnf(&Formula::not(x.clone()))).collect())
            }
            Formula::Implies(a, b) => Formula::and(vec![to_nnf(a), to_nnf(&Formula::not((**b).clone()))]),
        },
    }
}

#[derive(Debug, Clone)]
enum Atom {
    PosBool(String),
    NegBool(String),
    Cmp(CmpOp, Term, Term),
}

pub struct Solver {
    max_branches: usize,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    pub fn new() -> Self {
        Self { max_branches: 1024 }
    }

    /// Prove that `assumptions => goal` is valid (i.e., `assumptions && !goal` is UNSAT).
    pub fn prove(&self, assumptions: &[Formula], goal: &Formula) -> bool {
        let mut all = assumptions.to_vec();
        all.push(Formula::not(goal.clone()));
        let combined = Formula::and(all);
        self.check_sat(&combined) == SatResult::Unsat
    }

    /// Check satisfiability of a formula.
    /// Guaranteed sound: returns `SatResult::Unsat` ONLY when mathematically proven unsatisfiable.
    pub fn check_sat(&self, f: &Formula) -> SatResult {
        let nnf = to_nnf(f);
        let mut branches_used = 0usize;
        self.check_nnf(&nnf, &mut Vec::new(), &mut branches_used)
    }

    fn check_nnf(
        &self,
        f: &Formula,
        atoms: &mut Vec<Atom>,
        branches_used: &mut usize,
    ) -> SatResult {
        match f {
            Formula::False => SatResult::Unsat,
            Formula::True => self.check_conjunction(atoms),
            Formula::BoolVar(v) => {
                atoms.push(Atom::PosBool(v.clone()));
                let r = self.check_conjunction(atoms);
                atoms.pop();
                r
            }
            Formula::Not(inner) => {
                if let Formula::BoolVar(v) = inner.as_ref() {
                    atoms.push(Atom::NegBool(v.clone()));
                    let r = self.check_conjunction(atoms);
                    atoms.pop();
                    r
                } else {
                    SatResult::Unknown
                }
            }
            Formula::Cmp(op, a, b) => {
                atoms.push(Atom::Cmp(*op, a.clone(), b.clone()));
                let r = self.check_conjunction(atoms);
                atoms.pop();
                r
            }
            Formula::And(items) => self.check_and_list(items, 0, atoms, branches_used),
            Formula::Or(items) => {
                let mut any_unknown = false;
                for item in items {
                    *branches_used += 1;
                    if *branches_used > self.max_branches {
                        return SatResult::Unknown;
                    }
                    match self.check_nnf(item, atoms, branches_used) {
                        SatResult::Sat => return SatResult::Sat,
                        SatResult::Unknown => any_unknown = true,
                        SatResult::Unsat => {}
                    }
                }
                if any_unknown {
                    SatResult::Unknown
                } else {
                    SatResult::Unsat
                }
            }
            Formula::Implies(_, _) => unreachable!("NNF eliminates Implies"),
        }
    }

    fn check_and_list(
        &self,
        items: &[Formula],
        idx: usize,
        atoms: &mut Vec<Atom>,
        branches_used: &mut usize,
    ) -> SatResult {
        if idx >= items.len() {
            return self.check_conjunction(atoms);
        }
        match &items[idx] {
            Formula::False => SatResult::Unsat,
            Formula::True => self.check_and_list(items, idx + 1, atoms, branches_used),
            Formula::BoolVar(v) => {
                atoms.push(Atom::PosBool(v.clone()));
                let r = self.check_and_list(items, idx + 1, atoms, branches_used);
                atoms.pop();
                r
            }
            Formula::Not(inner) => {
                if let Formula::BoolVar(v) = inner.as_ref() {
                    atoms.push(Atom::NegBool(v.clone()));
                    let r = self.check_and_list(items, idx + 1, atoms, branches_used);
                    atoms.pop();
                    r
                } else {
                    SatResult::Unknown
                }
            }
            Formula::Cmp(op, a, b) => {
                atoms.push(Atom::Cmp(*op, a.clone(), b.clone()));
                let r = self.check_and_list(items, idx + 1, atoms, branches_used);
                atoms.pop();
                r
            }
            Formula::And(sub) => {
                let mut rest = Vec::with_capacity(sub.len() + items.len() - idx - 1);
                rest.extend(sub.iter().cloned());
                rest.extend(items[idx + 1..].iter().cloned());
                self.check_and_list(&rest, 0, atoms, branches_used)
            }
            Formula::Or(alts) => {
                // Quick pre-check: if current atoms are already UNSAT, prune immediately!
                if !atoms.is_empty() && self.check_conjunction(atoms) == SatResult::Unsat {
                    return SatResult::Unsat;
                }
                let mut any_unknown = false;
                for alt in alts {
                    *branches_used += 1;
                    if *branches_used > self.max_branches {
                        return SatResult::Unknown;
                    }
                    let mut rest = Vec::with_capacity(items.len() - idx);
                    rest.push(alt.clone());
                    rest.extend(items[idx + 1..].iter().cloned());
                    match self.check_and_list(&rest, 0, atoms, branches_used) {
                        SatResult::Sat => return SatResult::Sat,
                        SatResult::Unknown => any_unknown = true,
                        SatResult::Unsat => {}
                    }
                }
                if any_unknown {
                    SatResult::Unknown
                } else {
                    SatResult::Unsat
                }
            }
            Formula::Implies(_, _) => unreachable!(),
        }
    }

    fn check_conjunction(&self, atoms: &[Atom]) -> SatResult {
        let mut pos_bools = HashSet::new();
        let mut neg_bools = HashSet::new();
        let mut eqs: Vec<LinExpr> = Vec::new();
        let mut ineqs: Vec<LinExpr> = Vec::new();
        let mut nl_rels: Vec<NonLinRelation> = Vec::new();

        for atom in atoms {
            match atom {
                Atom::PosBool(v) => {
                    if neg_bools.contains(v) {
                        return SatResult::Unsat;
                    }
                    pos_bools.insert(v.clone());
                }
                Atom::NegBool(v) => {
                    if pos_bools.contains(v) {
                        return SatResult::Unsat;
                    }
                    neg_bools.insert(v.clone());
                }
                Atom::Cmp(op, a, b) => {
                    let la = linearize_term(a, &mut nl_rels);
                    let lb = linearize_term(b, &mut nl_rels);
                    match op {
                        CmpOp::Eq => {
                            if let Some(diff) = la.sub(&lb) {
                                eqs.push(diff);
                            }
                        }
                        CmpOp::Le => {
                            if let Some(diff) = la.sub(&lb) {
                                ineqs.push(diff.tighten_le());
                            }
                        }
                        CmpOp::Lt => {
                            if let Some(diff) = la.sub(&lb).and_then(|d| d.add(&LinExpr::from_const(1))) {
                                ineqs.push(diff.tighten_le());
                            }
                        }
                        CmpOp::Ge => {
                            if let Some(diff) = lb.sub(&la) {
                                ineqs.push(diff.tighten_le());
                            }
                        }
                        CmpOp::Gt => {
                            if let Some(diff) = lb.sub(&la).and_then(|d| d.add(&LinExpr::from_const(1))) {
                                ineqs.push(diff.tighten_le());
                            }
                        }
                        CmpOp::Ne => unreachable!("Ne is split in NNF"),
                    }
                }
            }
        }

        // Add sound interval / monotonicity lemmas for non-linear terms
        if !nl_rels.is_empty() {
            let bounds = extract_bounds(&eqs, &ineqs);
            let base_ineqs = ineqs.clone();
            for rel in &nl_rels {
                add_nonlinear_lemmas(rel, &bounds, &base_ineqs, &mut ineqs);
            }
        }

        // 1. Gaussian equality substitution for unit-coefficient equalities
        let mut remaining_eqs = Vec::new();
        for mut eq in eqs {
            if eq.coeffs.is_empty() {
                if eq.constant != 0 {
                    return SatResult::Unsat;
                }
                continue;
            }
            // Check gcd divisibility: sum(c_i * x_i) + k == 0 requires gcd(|c_i|) | k
            let mut g = 0i128;
            for &c in eq.coeffs.values() {
                g = gcd_i128(g, c.unsigned_abs());
            }
            if g > 1 && eq.constant % g != 0 {
                return SatResult::Unsat;
            }
            if g > 1 {
                for c in eq.coeffs.values_mut() {
                    *c /= g;
                }
                eq.constant /= g;
            }
            remaining_eqs.push(eq);
        }

        // Iteratively substitute variables with coefficient +-1
        let mut idx = 0;
        while idx < remaining_eqs.len() {
            let eq = remaining_eqs[idx].clone();
            if eq.coeffs.is_empty() {
                if eq.constant != 0 {
                    return SatResult::Unsat;
                }
                idx += 1;
                continue;
            }
            if let Some((var, &coeff)) = eq.coeffs.iter().find(|(_, c)| **c == 1 || **c == -1) {
                let var = var.clone();
                // coeff * var + rest == 0 => var == (-coeff) * rest
                let mut rest = eq.clone();
                rest.coeffs.remove(&var);
                if let Some(replacement) = rest.scale(-coeff) {
                    for j in (idx + 1)..remaining_eqs.len() {
                        if let Some(sub) = remaining_eqs[j].substitute(&var, &replacement) {
                            remaining_eqs[j] = sub;
                        }
                    }
                    for ineq in &mut ineqs {
                        if let Some(sub) = ineq.substitute(&var, &replacement) {
                            *ineq = sub.tighten_le();
                        }
                    }
                    idx += 1;
                    continue;
                }
            }
            // Convert non-unit equality to two inequalities
            ineqs.push(eq.tighten_le());
            if let Some(neg) = eq.scale(-1) {
                ineqs.push(neg.tighten_le());
            }
            idx += 1;
        }

        // 2. Fourier-Motzkin elimination over integers
        fourier_motzkin(&mut ineqs)
    }
}

fn extract_bounds(eqs: &[LinExpr], ineqs: &[LinExpr]) -> HashMap<String, (Option<i128>, Option<i128>)> {
    let mut bounds: HashMap<String, (Option<i128>, Option<i128>)> = HashMap::new();
    let mut record = |var: &str, lo: Option<i128>, hi: Option<i128>| {
        let entry = bounds.entry(var.to_string()).or_insert((None, None));
        if let Some(l) = lo {
            entry.0 = Some(entry.0.map_or(l, |cur| cur.max(l)));
        }
        if let Some(h) = hi {
            entry.1 = Some(entry.1.map_or(h, |cur| cur.min(h)));
        }
    };

    for eq in eqs {
        if eq.coeffs.len() == 1 {
            let (v, &c) = eq.coeffs.iter().next().unwrap();
            if c != 0 && eq.constant % c == 0 {
                let val = -eq.constant / c;
                record(v, Some(val), Some(val));
            }
        }
    }
    for ineq in ineqs {
        if ineq.coeffs.len() == 1 {
            let (v, &c) = ineq.coeffs.iter().next().unwrap();
            // c * v + k <= 0
            if c > 0 {
                // v <= floor(-k / c)
                let hi = floor_div(-ineq.constant, c);
                record(v, None, Some(hi));
            } else if c < 0 {
                // -c * v >= k => v >= ceil(k / -c)
                let lo = ceil_div(ineq.constant, -c);
                record(v, Some(lo), None);
            }
        }
    }
    bounds
}

fn eval_term_bounds(
    t: &Term,
    bounds: &HashMap<String, (Option<i128>, Option<i128>)>,
) -> (Option<i128>, Option<i128>) {
    match t {
        Term::Const(c) => (Some(*c), Some(*c)),
        Term::Var(v) => bounds.get(v).copied().unwrap_or((None, None)),
        Term::Add(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            (
                la.zip(lb).and_then(|(x, y)| x.checked_add(y)),
                ha.zip(hb).and_then(|(x, y)| x.checked_add(y)),
            )
        }
        Term::Sub(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            (
                la.zip(hb).and_then(|(x, y)| x.checked_sub(y)),
                ha.zip(lb).and_then(|(x, y)| x.checked_sub(y)),
            )
        }
        Term::Mul(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            if let (Some(l1), Some(h1), Some(l2), Some(h2)) = (la, ha, lb, hb) {
                let p = [
                    l1.checked_mul(l2),
                    l1.checked_mul(h2),
                    h1.checked_mul(l2),
                    h1.checked_mul(h2),
                ];
                if p.iter().all(|x| x.is_some()) {
                    let vs: Vec<i128> = p.into_iter().map(|x| x.unwrap()).collect();
                    return (vs.iter().copied().min(), vs.iter().copied().max());
                }
            }
            (None, None)
        }
        Term::Div(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            if let (Some(c1), Some(c2)) = (lb, hb) {
                if c1 == c2 && c1 > 0 && la.map_or(false, |x| x >= 0) {
                    return (la.map(|x| x / c1), ha.map(|x| x / c1));
                }
            }
            (None, None)
        }
        Term::Shl(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            if let Some(k) = const_shift_amt(b) {
                let f = 1i128 << k;
                return (la.and_then(|x| x.checked_mul(f)), ha.and_then(|x| x.checked_mul(f)));
            }
            (None, None)
        }
        Term::Shr(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            if let Some(k) = const_shift_amt(b) {
                let f = 1i128 << k;
                if la.map_or(false, |x| x >= 0) {
                    return (la.map(|x| x / f), ha.map(|x| x / f));
                }
            }
            (None, None)
        }
        Term::BitAnd(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            if la.map_or(false, |x| x >= 0) && lb.map_or(false, |x| x >= 0) {
                let hi = match (ha, hb) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    _ => None,
                };
                return (Some(0), hi);
            }
            (None, None)
        }
        Term::BitOr(a, b) | Term::BitXor(a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            if la.map_or(false, |x| x >= 0) && lb.map_or(false, |x| x >= 0) {
                let hi = ha.zip(hb).and_then(|(x, y)| bit_mask_upper(x.max(y)));
                return (Some(0), hi);
            }
            (None, None)
        }
        _ => (None, None),
    }
}

fn is_implied_nonneg(lin: &LinExpr, base_ineqs: &[LinExpr]) -> bool {
    if lin.coeffs.is_empty() {
        return lin.constant >= 0;
    }
    // Check if `lin <= -1` (i.e. `lin + 1 <= 0`) contradicts `base_ineqs`
    let Some(neg_goal) = lin.add(&LinExpr::from_const(1)) else {
        return false;
    };
    let mut test = base_ineqs.to_vec();
    test.push(neg_goal.tighten_le());
    fourier_motzkin(&mut test) == SatResult::Unsat
}

fn is_implied_pos(lin: &LinExpr, base_ineqs: &[LinExpr]) -> bool {
    if lin.coeffs.is_empty() {
        return lin.constant >= 1;
    }
    // Check if `lin <= 0` contradicts `base_ineqs`
    let mut test = base_ineqs.to_vec();
    test.push(lin.tighten_le());
    fourier_motzkin(&mut test) == SatResult::Unsat
}

fn add_nonlinear_lemmas(
    rel: &NonLinRelation,
    bounds: &HashMap<String, (Option<i128>, Option<i128>)>,
    base_ineqs: &[LinExpr],
    ineqs: &mut Vec<LinExpr>,
) {
    match rel {
        NonLinRelation::Mul(name, a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            let lin_b = linearize_term(b, &mut dummy);
            let a_nonneg = la.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_a, base_ineqs);
            let b_nonneg = lb.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_b, base_ineqs);
            // If both are non-negative, product >= 0
            if a_nonneg && b_nonneg {
                // -name <= 0
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
            }
            // Interval multiplication bounds if all 4 endpoints exist
            if let (Some(la), Some(ha), Some(lb), Some(hb)) = (la, ha, lb, hb) {
                let prods = [
                    la.checked_mul(lb),
                    la.checked_mul(hb),
                    ha.checked_mul(lb),
                    ha.checked_mul(hb),
                ];
                if prods.iter().all(|p| p.is_some()) {
                    let vals: Vec<i128> = prods.into_iter().map(|p| p.unwrap()).collect();
                    let min_p = *vals.iter().min().unwrap();
                    let max_p = *vals.iter().max().unwrap();
                    // name >= min_p  => -name + min_p <= 0
                    if let Some(le) = LinExpr::from_const(min_p).sub(&LinExpr::from_var(name.clone())) {
                        ineqs.push(le);
                    }
                    // name <= max_p  => name - max_p <= 0
                    if let Some(le) = LinExpr::from_var(name.clone()).sub(&LinExpr::from_const(max_p)) {
                        ineqs.push(le);
                    }
                }
            }
        }
        NonLinRelation::Div(name, a, b) => {
            let (la, _) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            let lin_b = linearize_term(b, &mut dummy);
            let a_nonneg = la.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_a, base_ineqs);
            let b_pos = lb.map_or(false, |x| x >= 1) || is_implied_pos(&lin_b, base_ineqs);
            // If a >= 0 and b > 0, then 0 <= a / b <= a
            if a_nonneg && b_pos {
                // name >= 0
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
                // name <= a
                if let Some(le) = LinExpr::from_var(name.clone()).sub(&lin_a) {
                    ineqs.push(le);
                }
            }
            // If b is a positive constant c: c * name <= a and a <= c * name + (c - 1) (for a >= 0)
            if let (Some(c1), Some(c2)) = (lb, hb) {
                if c1 == c2 && c1 > 0 && a_nonneg {
                    if let Some(cn) = LinExpr::from_var(name.clone()).scale(c1) {
                        if let Some(le1) = cn.sub(&lin_a) {
                            ineqs.push(le1.tighten_le());
                        }
                        if let Some(le2) = lin_a
                            .sub(&cn)
                            .and_then(|d| d.sub(&LinExpr::from_const(c1 - 1)))
                        {
                            ineqs.push(le2.tighten_le());
                        }
                    }
                }
            }
        }
        NonLinRelation::Mod(name, a, b) => {
            let (la, _) = eval_term_bounds(a, bounds);
            let (lb, _) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            let lin_b = linearize_term(b, &mut dummy);
            let a_nonneg = la.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_a, base_ineqs);
            let b_pos = lb.map_or(false, |x| x >= 1) || is_implied_pos(&lin_b, base_ineqs);
            if a_nonneg && b_pos {
                // 0 <= name < b
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
                if let Some(le) = LinExpr::from_var(name.clone())
                    .sub(&lin_b)
                    .and_then(|d| d.add(&LinExpr::from_const(1)))
                {
                    ineqs.push(le.tighten_le());
                }
            }
        }
        NonLinRelation::BitAnd(name, a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            let lin_b = linearize_term(b, &mut dummy);
            let a_nonneg = la.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_a, base_ineqs);
            let b_nonneg = lb.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_b, base_ineqs);
            if a_nonneg && b_nonneg {
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
                if let Some(le) = LinExpr::from_var(name.clone()).sub(&lin_a) {
                    ineqs.push(le.tighten_le());
                }
                if let Some(le) = LinExpr::from_var(name.clone()).sub(&lin_b) {
                    ineqs.push(le.tighten_le());
                }
                if let Some(h) = ha {
                    if let Some(le) = LinExpr::from_var(name.clone()).sub(&LinExpr::from_const(h)) {
                        ineqs.push(le);
                    }
                }
                if let Some(h) = hb {
                    if let Some(le) = LinExpr::from_var(name.clone()).sub(&LinExpr::from_const(h)) {
                        ineqs.push(le);
                    }
                }
            }
        }
        NonLinRelation::BitOr(name, a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            let lin_b = linearize_term(b, &mut dummy);
            let a_nonneg = la.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_a, base_ineqs);
            let b_nonneg = lb.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_b, base_ineqs);
            if a_nonneg && b_nonneg {
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
                // For non-negative operands, a | b >= a and a | b >= b
                if let Some(le) = lin_a.sub(&LinExpr::from_var(name.clone())) {
                    ineqs.push(le.tighten_le());
                }
                if let Some(le) = lin_b.sub(&LinExpr::from_var(name.clone())) {
                    ineqs.push(le.tighten_le());
                }
                if let (Some(h1), Some(h2)) = (ha, hb) {
                    if let Some(upper) = bit_mask_upper(h1.max(h2)) {
                        if let Some(le) =
                            LinExpr::from_var(name.clone()).sub(&LinExpr::from_const(upper))
                        {
                            ineqs.push(le);
                        }
                    }
                }
            }
        }
        NonLinRelation::BitXor(name, a, b) => {
            let (la, ha) = eval_term_bounds(a, bounds);
            let (lb, hb) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            let lin_b = linearize_term(b, &mut dummy);
            let a_nonneg = la.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_a, base_ineqs);
            let b_nonneg = lb.map_or(false, |x| x >= 0) || is_implied_nonneg(&lin_b, base_ineqs);
            if a_nonneg && b_nonneg {
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
                if let (Some(h1), Some(h2)) = (ha, hb) {
                    if let Some(upper) = bit_mask_upper(h1.max(h2)) {
                        if let Some(le) =
                            LinExpr::from_var(name.clone()).sub(&LinExpr::from_const(upper))
                        {
                            ineqs.push(le);
                        }
                    }
                }
            }
        }
        NonLinRelation::Shl(name, a, b) => {
            let (la, _) = eval_term_bounds(a, bounds);
            let (lb, _) = eval_term_bounds(b, bounds);
            if la.map_or(false, |x| x >= 0) && lb.map_or(false, |x| x >= 0) {
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
            }
        }
        NonLinRelation::Shr(name, a, b) => {
            let (la, _) = eval_term_bounds(a, bounds);
            let (lb, _) = eval_term_bounds(b, bounds);
            let mut dummy = Vec::new();
            let lin_a = linearize_term(a, &mut dummy);
            if la.map_or(false, |x| x >= 0) && lb.map_or(false, |x| x >= 0) {
                if let Some(le) = LinExpr::from_var(name.clone()).scale(-1) {
                    ineqs.push(le);
                }
                if let Some(le) = LinExpr::from_var(name.clone()).sub(&lin_a) {
                    ineqs.push(le.tighten_le());
                }
            }
        }
    }
}

fn fourier_motzkin(ineqs: &mut Vec<LinExpr>) -> SatResult {
    const MAX_INEQS: usize = 512;

    // Normalize and check immediate contradictions
    for ineq in ineqs.iter_mut() {
        *ineq = ineq.tighten_le();
        if ineq.coeffs.is_empty() && ineq.constant > 0 {
            return SatResult::Unsat;
        }
    }
    ineqs.retain(|i| !i.coeffs.is_empty());

    // Deduplicate
    let mut current: Vec<LinExpr> = Vec::new();
    for i in ineqs.drain(..) {
        if !current.contains(&i) {
            current.push(i);
        }
    }

    loop {
        if current.is_empty() {
            return SatResult::Sat;
        }
        // Collect all remaining variables and pick the one with minimum pos * neg product
        let mut counts: HashMap<String, (usize, usize)> = HashMap::new();
        for ineq in &current {
            for (v, &c) in &ineq.coeffs {
                let e = counts.entry(v.clone()).or_insert((0, 0));
                if c > 0 {
                    e.0 += 1;
                } else if c < 0 {
                    e.1 += 1;
                }
            }
        }
        if counts.is_empty() {
            return SatResult::Sat;
        }

        let (var, (pos_n, neg_n)) = counts
            .into_iter()
            .min_by_key(|(_, (p, n))| p.saturating_mul(*n))
            .unwrap();

        if current.len().saturating_add(pos_n.saturating_mul(neg_n)) > MAX_INEQS {
            return SatResult::Unknown;
        }

        let mut pos = Vec::new();
        let mut neg = Vec::new();
        let mut next = Vec::new();

        for ineq in current {
            match ineq.coeffs.get(&var).copied().unwrap_or(0) {
                c if c > 0 => pos.push((c, ineq)),
                c if c < 0 => neg.push((-c, ineq)),
                _ => next.push(ineq),
            }
        }

        // Combine every positive and negative inequality to eliminate `var`
        for (cp, ip) in &pos {
            for (cn, ineg) in &neg {
                let g = gcd_i128(*cp, *cn as u128);
                let mp = cn / g;
                let mn = cp / g;
                let Some(sp) = ip.scale(mp) else {
                    return SatResult::Unknown;
                };
                let Some(sn) = ineg.scale(mn) else {
                    return SatResult::Unknown;
                };
                let Some(combined) = sp.add(&sn) else {
                    return SatResult::Unknown;
                };
                let tightened = combined.tighten_le();
                if tightened.coeffs.is_empty() {
                    if tightened.constant > 0 {
                        return SatResult::Unsat;
                    }
                } else if !next.contains(&tightened) {
                    next.push(tightened);
                }
            }
        }

        current = next;
    }
}
