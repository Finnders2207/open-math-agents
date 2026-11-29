import Mathlib

namespace SparseHalfResearch
open Finset
open scoped BigOperators

/-- Edge incidence counted from a random root equals the second moment of degrees. -/
theorem neighborhood_moment {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → ι → ℝ)
    (symm : ∀ i j, A i j = A j i) (d : ι → ℝ) (hd : ∀ i, d i = ∑ j, w j*A i j) :
    (∑ i, w i*(∑ j, w j*A i j*d j)) = ∑ j, w j*(d j)^2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc ∑ i, w i*(w j*A i j*d j) = ∑ i, (w j*d j)*(w i*A j i) := by
         apply Finset.sum_congr rfl
         intro i _
         rw [symm i j]
         ring
       _ = w j*(d j)^2 := by rw [← Finset.mul_sum, ← hd j]; ring

/-- The two removal profiles. The right hand side in each branch is the cost
after multiplication by its positive denominator. Degrees and costs are normalized. -/
theorem exists_removal_root {ι : Type*} [Fintype ι] [Nonempty ι]
    (w d t : ι → ℝ) (p a : ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hp : ∑ i, w i*d i = p) (hm : ∑ i, w i*t i = ∑ i, w i*(d i)^2)
    (p0 : 0 ≤ p) (a0 : 0 < a) (a1 : a ≤ 1/2)
    (cutoff : p*a ≤ 4*(1-a)*(p-a)) :
    ∃ i, (a ≤ d i ∧ p*d i ≤ t i) ∨
      (d i < a ∧ (1-a)^2*(p/2-t i) ≤ (p/2-p*a)*(1-d i)^2) := by
  classical
  by_contra bad
  have fail (i : ι) := fun h => bad (Exists.intro i h)
  have cpos : 0 < 1-a := by linarith
  have pt (i : ι) : t i < p*d i+(p-d i)^2 := by
    by_cases h : a ≤ d i
    · have hb : t i < p*d i := by
        by_contra! hn
        exact fail i (Or.inl ⟨h,hn⟩)
      linarith [sq_nonneg (p-d i)]
    · have h' := lt_of_not_ge h
      have hb : (p/2-p*a)*(1-d i)^2 < (1-a)^2*(p/2-t i) := by
        by_contra! hn
        exact fail i (Or.inr ⟨h',hn⟩)
      have fac : a+(1-2*a)*d i ≤ 2*a*(1-a) := by
        have := mul_nonneg (show 0 ≤ 1-2*a by linarith) (sub_nonneg.mpr h'.le)
        nlinarith only [this]
      have k1 := mul_le_mul_of_nonneg_left fac (mul_nonneg p0 (sub_nonneg.mpr h'.le))
      have k2 := mul_le_mul_of_nonneg_right cutoff (mul_nonneg (show 0≤2*(1-a) by linarith) (sub_nonneg.mpr h'.le))
      have k3 := mul_nonneg (sq_nonneg ((p-a)-(a-d i))) (sq_nonneg (1-a))
      by_contra! hn
      have k4 := mul_le_mul_of_nonneg_left hn (sq_nonneg (1-a))
      nlinarith only [hb,k1,k2,k3,k4]
  have strict : (∑ i, w i*t i) < ∑ i, w i*(p*d i+(p-d i)^2) := by
    apply Finset.sum_lt_sum
    · intro i _; exact (mul_lt_mul_of_pos_left (pt i) (hw i)).le
    · exact ⟨Classical.choice (inferInstance : Nonempty ι), Finset.mem_univ _, mul_lt_mul_of_pos_left (pt _) (hw _)⟩
  have eq : (∑ i, w i*(p*d i+(p-d i)^2)) = ∑ i, w i*(d i)^2 := by
    calc _ = ∑ i, ((w i*(d i)^2-p*(w i*d i))+p^2*w i) := by
               apply Finset.sum_congr rfl
               intro i _
               ring
         _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hp,hw1]; ring
  linarith

end SparseHalfResearch
