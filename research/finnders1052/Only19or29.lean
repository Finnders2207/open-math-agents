import ForcedA
import ForcedB
import HighNo79
import SourceUnique

/-! On the high-exponent branch the only possible suppliers of five are nineteen and twenty-nine. -/
namespace SparseSources1052

theorem high_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hfive : 5 ∣ n)
    (hlo : 64 ≤ padicValNat 2 n) (high : 128 ∣ padicValNat 2 n) :
    11 ∣ n ∧ ¬ 79 ∣ n ∧ ∃ q ∈ ({19,29} : Finset ℕ), q ∣ n ∧
      (∀ r : ℕ, r.Prime → r ∣ n → 5 ∣ r+1 → r=q) := by
  have h11 := forceA h hiff he hfive hlo
  have absent := high_excludes_79 h hiff he hfive hlo h11 high
  obtain ⟨q,hq,hd,uniq,_⟩ := identify_supplier h hiff he (forceB h hiff he hfive hlo)
  refine ⟨h11,absent,q,?_,hd,uniq⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq ⊢
  exact hq.elim Or.inl (fun hy => hy.elim Or.inr (fun hz => False.elim (absent (hz ▸ hd))))

end SparseSources1052
#print axioms SparseSources1052.high_suppliers
