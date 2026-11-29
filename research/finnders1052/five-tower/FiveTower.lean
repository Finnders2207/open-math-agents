import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! Each successive factor of five in the binary exponent forces a fresh
prime congruent to two modulo three in the binary component. -/
namespace FiveTower
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

private theorem empty_budget {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (m2 : n.factorization 2 % 4 = 2)
    (empty : ∀ p∈n.primeFactors,p≠2 → ¬5 ∣ 1+p^n.factorization p) :
    n.factorization 5 = 1+padicValNat 5 (n.factorization 2) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := fun p : ℕ => 1+p^n.factorization p
  have E := prod_eq_two_mul up
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  let R := ∏ p ∈ n.primeFactors.erase 2, F p
  have rest : Nat.Coprime 5 R := Nat.Coprime.prod_right (fun p hp =>
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (empty p (mem_erase.mp hp).2 (mem_erase.mp hp).1))
  have id : F 2*R=2*n := (Finset.mul_prod_erase n.primeFactors F two).trans E
  have rpos : R≠0 := by
    dsimp [R,F]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have val := congrArg (padicValNat 5) id
  rw [padicValNat.mul (by dsimp [F]; positivity) rpos,padicValNat.mul (by decide) up.2.ne'] at val
  have vz := padicValNat.eq_zero_of_not_dvd ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp rest)
  have vt : padicValNat 5 2=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [vz,vt,add_zero,zero_add] at val
  let a := n.factorization 2
  let u := 2*(a/4)+1
  have shape : a=2*u := by dsimp [u,a]; omega
  have odd : Odd u := ⟨a/4,rfl⟩
  have lte := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1)
    (by decide : Odd 5) (by decide) (by decide) odd
  have vfive : padicValNat 5 (4+1) = 1 := by norm_num
  simp only [one_pow,vfive] at lte
  have vp : padicValNat 5 a = padicValNat 5 u := by
    rw [shape,padicValNat.mul (by decide) odd.pos.ne',vt,zero_add]
  rw [Nat.factorization_def n (by decide : Nat.Prime 5),← val]
  change padicValNat 5 (1+2^a)=1+padicValNat 5 a
  rw [vp,shape,pow_mul]
  simpa only [Nat.add_comm 1 _,show (2:ℕ)^2=4 by decide] using lte

-- The parity lemmas are reused from the Fermat-parity reduction, PR #63680.
private theorem residue_prime {F : ℕ} (res : F%3=2) :
    ∃ q∈F.primeFactors, q%3=2 ∧ Odd (F.factorization q) := by
  by_contra no
  have one (p : ℕ) (hp : p∈F.primeFactors) : p^(F.factorization p)%3=1 := by
    have notzero : p%3≠0 := by
      intro h
      have v := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    by_cases e : p%3=1
    · rw [Nat.pow_mod,e]; simp
    have two : p%3=2 := by omega
    have ev := (Nat.even_or_odd (F.factorization p)).resolve_right (fun o => no ⟨p,hp,two,o⟩)
    obtain ⟨j,hj⟩ := ev
    have sq : p^2%3=1 := by rw [Nat.pow_mod,two]
    rw [hj,←two_mul,pow_mul,Nat.pow_mod,sq]; simp
  have allone (U : Finset ℕ) (sub : U⊆F.primeFactors) : (∏ p∈U,p^F.factorization p)%3=1 := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [Finset.prod_insert hp,Nat.mul_mod,one p (sub (Finset.mem_insert_self _ _)),
        ih (fun _ hx => sub (Finset.mem_insert_of_mem hx))]
  have e := allone F.primeFactors (Finset.Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : F≠0)] at e
  omega

private theorem odd_source {n q a : ℕ} (nz : n≠0) (pq : q.Prime)
    (even : Even (n.factorization q)) (odd : Odd ((2^a+1).factorization q))
    (bal : n.factorization q = (2^a+1).factorization q +
        ∑ p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) :
    ∃ p∈n.primeFactors.erase 2,p≠q ∧ Odd ((1+p^n.factorization p).factorization q) := by
  by_contra no
  have each (p : ℕ) (hp : p∈n.primeFactors.erase 2) : Even ((1+p^n.factorization p).factorization q) := by
    by_cases eq : p=q
    · subst p
      have hpP := Finset.mem_of_mem_erase hp
      have he := pq.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hpP)
      have dv : q∣q^n.factorization q := dvd_pow_self _ (by omega)
      have ne : ¬q∣1+q^n.factorization q := fun d => pq.not_dvd_one ((Nat.dvd_add_left dv).mp d)
      rw [Nat.factorization_eq_zero_of_not_dvd ne]
      exact ⟨0,rfl⟩
    · exact (Nat.even_or_odd _).resolve_right (fun o => no ⟨p,hp,eq,o⟩)
  have es : Even (∑ p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) :=
    Finset.sum_induction _ (fun v : ℕ => Even v) (fun x y hx hy => hx.add hy) ⟨0,rfl⟩ each
  obtain ⟨x,hx⟩ := even
  obtain ⟨y,hy⟩ := odd
  obtain ⟨z,hz⟩ := es
  omega

def seeds (x : ℕ) := (x+1).primeFactors.filter
  (fun q => q % 3 = 2 ∧ (q=5 ∨ Odd ((x+1).factorization q)))

private theorem layer {x : ℕ} (res : x%15=4) (xeven : 2∣x) : seeds x ⊂ seeds (x^5) := by
  let t := x/15
  have xeq : x=15*t+4 := by dsimp [t]; omega
  let b := 3*t+1
  let h := 40+525*t+2250*t^2+3375*t^3
  let y := b*h+1
  have factor : x^5+1=(x+1)*(5*y) := by rw [xeq]; dsimp [y,b,h]; ring
  have yform : y = 41+645*t+3825*t^2+10125*t^3+10125*t^4 := by dsimp [y,b,h]; ring
  have y3 : y%3=2 := by rw [yform]; omega
  have y5 : y%5=1 := by rw [yform]; omega
  obtain ⟨q,qmem,q3,qodd⟩ := residue_prime y3
  obtain ⟨qp,qy,_⟩ := Nat.mem_primeFactors.mp qmem
  have ny : y≠0 := by omega
  have nf : ¬q∣5 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 5)).mp h
    subst q
    have := Nat.mod_eq_zero_of_dvd qy
    omega
  have old : ¬q∣x+1 := by
    intro dv
    have xb : x+1=5*b := by rw [xeq]; dsimp [b]; ring
    rw [xb] at dv
    rcases qp.dvd_mul.mp dv with a | a
    · have e := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 5)).mp a
      subst q
      have := Nat.mod_eq_zero_of_dvd qy
      omega
    · exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left a h)).mpr qy)
  have nested : x+1 ∣ x^5+1 := ⟨5*y,factor⟩
  have fresh : q ∈ seeds (x^5) := by
    apply mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨qp, factor ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right qy 5) (x+1), by positivity⟩,q3,Or.inr ?_⟩
    rw [factor,Nat.factorization_mul (by positivity) (Nat.mul_ne_zero (by decide) ny),Finsupp.add_apply,
      Nat.factorization_mul (by decide) ny,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd old,
      Nat.factorization_eq_zero_of_not_dvd nf,zero_add,zero_add]
    exact qodd
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨mem,pm,fiveOrOdd⟩ := mem_filter.mp hp
    have pd := Nat.dvd_of_mem_primeFactors mem
    obtain ⟨pr,_,_⟩ := Nat.mem_primeFactors.mp mem
    refine mem_filter.mpr ⟨Nat.primeFactors_mono nested (by positivity) mem,pm,?_⟩
    rcases fiveOrOdd with h | h
    · exact Or.inl h
    by_cases eq : p=5
    · exact Or.inl eq
    have notFive : ¬p∣5 := fun h => eq ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h)
    have notX : ¬p∣x := fun h => pr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr pd)
    have : Fact p.Prime := ⟨pr⟩
    have p2 : p≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right xeven).mpr pd)
    have lte := padicValNat.pow_add_pow (pr.odd_of_ne_two p2) pd notX (by decide : Odd (5:ℕ))
    simp only [one_pow,padicValNat.eq_zero_of_not_dvd notFive,add_zero] at lte
    apply Or.inr
    rw [Nat.factorization_def _ pr,lte,←Nat.factorization_def _ pr]
    exact h
  intro eq
  rw [←eq] at fresh
  exact old (Nat.dvd_of_mem_primeFactors (mem_filter.mp fresh).1)

theorem layers (j : ℕ) : j+1 ≤ (seeds (4^(5^j))).card := by
  have res : ∀ k : ℕ, (4^(5^k):ℕ)%15=4 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,pow_mul,Nat.pow_mod,ih]
  induction j with
  | zero =>
    change 1 ≤ (seeds 4).card
    apply Finset.card_pos.mpr
    exact ⟨5,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩,by decide,Or.inl rfl⟩⟩
  | succ j ih =>
    have strict := card_lt_card (layer (res j) ((by decide : 2∣4).trans (dvd_pow_self 4 (by positivity : 5^j≠0))))
    rw [pow_succ (5:ℕ),pow_mul]
    omega

/-- In the absence of an odd five-source, the exponent of five is at most the
number of distinct repeated odd primes that are two modulo three. -/
theorem repeated_count {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (win : n.factorization 2 % 4 = 2)
    (empty : ∀ p∈n.primeFactors,p≠2 → ¬5∣1+p^n.factorization p)
    (ev : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0) :
    n.factorization 5 ≤ (n.primeFactors.filter (fun p => p≠2 ∧ p%3=2 ∧ p^2∣n)).card := by
  let a := n.factorization 2
  let j := padicValNat 5 a
  have va := empty_budget up win empty
  have apos : a≠0 := by dsimp [a]; omega
  have v5 : 5^j ∣ a := (show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization apos |>.mpr
    (by simp [j,Nat.factorization_def _ (by decide : Nat.Prime 5)])
  obtain ⟨v,hv⟩ := v5
  have av : a%4=2 := win
  have f4 : (5^j:ℕ)%4=1 := by rw [Nat.pow_mod]; simp
  have vm : v%4=2 := by rw [hv,Nat.mul_mod,f4] at av; simpa using av
  let u := 2*(v/4)+1
  have vu : v=2*u := by dsimp [u]; omega
  have odd : Odd u := ⟨v/4,rfl⟩
  have aeq : a = (2*5^j)*u := by rw [hv,vu]; ring
  have inh := odd.add_dvd_pow_add_pow ((4^(5^j):ℕ):ℤ) 1
  simp only [one_pow] at inh
  have inh' : (4^(5^j):ℕ)+1 ∣ (4^(5^j):ℕ)^u+1 := by exact_mod_cast inh
  have bin : (4^(5^j):ℕ)+1 ∣ 1+2^a := by rw [aeq,pow_mul,pow_mul,Nat.add_comm 1]; exact inh'
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  let F := fun p : ℕ => 1+p^n.factorization p
  have comp : F 2∣2*n := by rw [←prod_eq_two_mul up]; exact dvd_prod_of_mem F two
  have sub : seeds (4^(5^j)) ⊆ n.primeFactors.filter (fun p => p≠2 ∧ p%3=2 ∧ p^2∣n) := by
    intro p hp
    obtain ⟨mem,pm,_⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have ne : p≠2 := by
      intro eq
      subst p
      have pw := dvd_pow_self 4 (by positivity : 5^j≠0)
      have d : 2∣(4^(5^j):ℕ) := dvd_trans (by decide : 2∣4) pw
      exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right d).mpr dv)
    have c := pr.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    have pn : p∣n := c.dvd_of_dvd_mul_left (dv.trans (bin.trans comp))
    have pmem := Nat.mem_primeFactors.mpr ⟨pr,pn,up.2.ne'⟩
    have pos := pr.factorization_pos_of_dvd up.2.ne' pn
    have even := ev p pmem pm
    exact mem_filter.mpr ⟨pmem,ne,pm,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
  have result := (layers j).trans (card_le_card sub)
  simpa only [va,Nat.add_comm 1 _,j,a] using result
/-- When the binary exponent is 2·5^j·u, at least j different non-five primes
must be accounted for. Each either divides u or receives an odd valuation
from some odd prime component of n. They are distinct targets; the supplying
component need not be different for every target. -/
theorem source_targets {n j u : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd u) (aeq : n.factorization 2=(2*5^j)*u)
    (ev : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=0) :
    ∃ T : Finset ℕ, j ≤ T.card ∧ ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠5 ∧ q%3=2 ∧ q^2∣n ∧
      (q∣u ∨ ∃ p∈n.primeFactors.erase 2, p≠q ∧ Odd ((1+p^n.factorization p).factorization q)) := by
  let x : ℕ := 4^(5^j)
  let S := seeds x
  have count : j+1 ≤ S.card := layers j
  refine ⟨S.erase 5,?_,?_⟩
  · by_cases mem : 5∈S
    · rw [card_erase_of_mem mem]; omega
    · rw [erase_eq_of_notMem mem]; omega
  intro q hq
  obtain ⟨q5,mem⟩ := mem_erase.mp hq
  obtain ⟨prf,q3,alt⟩ := mem_filter.mp mem
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp prf
  have qodd := alt.resolve_left q5
  have q2 : q≠2 := by
    rintro rfl
    have pw : 2∣x := (by decide : 2∣4).trans (dvd_pow_self 4 (by positivity : 5^j≠0))
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right pw).mpr qd)
  let : Fact q.Prime := ⟨qp⟩
  have bin : 2^n.factorization 2+1 = x^u+1 := by rw [aeq,pow_mul,pow_mul]; rfl
  have inherit := odd.add_dvd_pow_add_pow (x:ℤ) 1
  simp only [one_pow] at inherit
  have inherits : x+1 ∣ x^u+1 := by exact_mod_cast inherit
  let F := fun p : ℕ => 1+p^n.factorization p
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  have E : F 2 * (∏ p∈n.primeFactors.erase 2,F p)=2*n :=
    (Finset.mul_prod_erase n.primeFactors F two).trans (prod_eq_two_mul up)
  have qb : q∣F 2 := by simpa only [F,Nat.add_comm 1 _,bin] using qd.trans inherits
  have cop := qp.coprime_iff_not_dvd.mpr (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  have qn : q∣n := cop.dvd_of_dvd_mul_left (E ▸ dvd_mul_of_dvd_left qb _)
  have qm := Nat.mem_primeFactors.mpr ⟨qp,qn,up.2.ne'⟩
  have even := ev q qm q3
  have pos := qp.factorization_pos_of_dvd up.2.ne' qn
  refine ⟨qp,q2,q5,q3,(qp.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega),?_⟩
  by_cases divides : q∣u
  · exact Or.inl divides
  have notX : ¬q∣x := fun h => qp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr qd)
  have lte := padicValNat.pow_add_pow (qp.odd_of_ne_two q2) qd notX odd
  simp only [one_pow,padicValNat.eq_zero_of_not_dvd divides,add_zero] at lte
  have oddBin : Odd ((2^n.factorization 2+1).factorization q) := by
    rw [bin,Nat.factorization_def _ qp,lte,←Nat.factorization_def _ qp]
    exact qodd
  have hp0 : (∏ p∈n.primeFactors.erase 2,F p)≠0 := prod_ne_zero_iff.mpr (fun p _ => by dsimp [F]; positivity)
  have budget := congrArg (fun t : ℕ => t.factorization q) E
  rw [Nat.factorization_mul (by dsimp [F]; positivity) hp0,Finsupp.add_apply,
    Nat.factorization_prod (fun p _ => by dsimp [F]; positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) up.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (qp.coprime_iff_not_dvd.mp cop),zero_add] at budget
  apply Or.inr
  apply odd_source up.2.ne' qp (Nat.even_iff.mpr even) oddBin
  simpa only [F,Nat.add_comm 1 (2^n.factorization 2)] using budget.symm

end FiveTower
#print axioms FiveTower.layers
#print axioms FiveTower.repeated_count
#print axioms FiveTower.source_targets
