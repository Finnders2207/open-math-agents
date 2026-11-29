import Neighborhood

namespace SparseHalfResearch
open Finset
open scoped BigOperators

private def interaction {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (A : ι → ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i, w i*u i*(∑ j, w j*A i j*v j)

private theorem lin_right {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (A : ι → ι → ℝ) (u v z : ι → ℝ) (k h : ℝ) :
    interaction w A u (fun i => k*v i+h*z i) =
    k*interaction w A u v+h*interaction w A u z := by
  unfold interaction
  rw [Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem interaction_sym {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (A : ι → ι → ℝ) (hs : ∀ i j, A i j=A j i) (u v : ι → ℝ) :
    interaction w A u v=interaction w A v u := by
  unfold interaction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

/-- In a finite weighted triangle-free graph, one can omit mass a and remove
at least p*a edge mass under the stated average-degree condition. The symmetric
zero-one kernel A is the adjacency matrix and w sums to one. -/
theorem weighted_removal {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (A : ι → ι → ℝ) (hw : ∀ i, 0<w i) (hw1 : ∑ i, w i=1)
    (symm : ∀ i j, A i j=A j i) (bit : ∀ i j, A i j=0 ∨ A i j=1)
    (free : ∀ i j k, A i j*A j k*A i k=0)
    (p a : ℝ) (hp : p=∑ i, w i*(∑ j, w j*A i j))
    (a0 : 0<a) (a1 : a≤1/2) (cutoff : p*a ≤ 4*(1-a)*(p-a)) :
    ∃ z : ι → ℝ, (∀ i, 0≤z i ∧ z i≤1) ∧ (∑ i, w i*z i)=1-a ∧
      (∑ i, w i*z i*(∑ j, w j*A i j*z j))/2 ≤ (1-2*a)*(p/2) := by
  classical
  let d (i : ι) := ∑ j, w j*A i j
  let t (i : ι) := ∑ j, w j*A i j*d j
  have posA (i j : ι) : 0≤A i j := by rcases bit i j with h|h <;> rw [h] <;> norm_num
  have posd (i : ι) : 0≤d i := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (posA i j))
  have posp : 0≤p := by rw [hp]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (posd i))
  obtain ⟨i,hi⟩ := exists_removal_root w d t p a hw hw1 hp.symm
    (neighborhood_moment w A symm d (fun _ => rfl)) posp a0 a1 cutoff
  let unit : ι → ℝ := fun _ => 1
  let N := A i
  have U : interaction w A unit unit=p := by simpa [interaction,unit] using hp.symm
  have B : interaction w A N unit=t i := by simp [interaction,unit,N,t,d]
  have NN : interaction w A N N=0 := by
    unfold interaction
    simp_rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    change w j * A i j * (w k*A j k*A i k) = 0
    nlinarith only [congrArg (fun z : ℝ => w j*w k*z) (free i j k)]
  have profile (s k : ℝ) :
      interaction w A (fun j => s*unit j+k*N j) (fun j => s*unit j+k*N j)
       = s^2*p+2*s*k*t i := by
    rw [lin_right,interaction_sym w A symm _ unit, interaction_sym w A symm _ N,
        lin_right,lin_right,interaction_sym w A symm unit N,U, B,NN]
    ring
  have mass (s k : ℝ) : (∑ j, w j*(s*unit j+k*N j))=s+k*d i := by
    calc _ = ∑ j, (s*w j+k*(w j*A i j)) := by
               apply Finset.sum_congr rfl
               intro j _
               dsimp [unit,N]
               ring
         _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hw1]; simp [d]
  rcases hi with ⟨h,ht⟩|⟨h,ht⟩
  · have dp : 0<d i := a0.trans_le h
    refine ⟨fun j => 1*unit j+(-(a/d i))*N j, ?_, ?_, ?_⟩
    · intro j
      rcases bit i j with hj|hj <;> simp [unit,N,hj]
      exact ⟨(div_le_one dp).mpr h, div_nonneg a0.le dp.le⟩
    · rw [mass]; field_simp; ring
    · change interaction w A _ _ / 2 ≤ _
      rw [profile]
      field_simp [ne_of_gt dp]
      nlinarith only [mul_le_mul_of_nonneg_left ht a0.le]
  · have dp : 0<1-d i := by linarith
    let s := (1-a)/(1-d i)
    have s0 : 0 ≤ s := div_nonneg (by linarith) dp.le
    have s1 : s ≤ 1 := (div_le_one dp).mpr (by linarith)
    refine ⟨fun j => s*unit j+(-s)*N j, ?_, ?_, ?_⟩
    · intro j
      rcases bit i j with hj|hj <;> simp [unit,N,hj,s0,s1]
    · rw [mass]; dsimp [s]; field_simp; ring
    · change interaction w A _ _ / 2 ≤ _
      rw [profile]
      dsimp [s]
      calc _ = ((1-a)^2*(p/2-t i))/(1-d i)^2 := by field_simp; ring
           _ ≤ _ := by
             apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
             nlinarith only [ht]

end SparseHalfResearch
