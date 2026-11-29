import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2

/-! The search-tree soundness proof adapts the contributions of marian2js, aroth01 and adammcarter in PR 41021. Here 5 remains open. -/
namespace OMA.P_Finnders1052Supplier
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed (67, 661), and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 67 && c != 661 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- How many more factors 3 the product of the `p + 1` can take. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  Nat.findGreatest (fun c => (3 ^ c * succProd X) % 3 ^ 12 ≠ 0) 11

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range (ledgerLeft X + 1)).all (fun j =>
      decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 177147 * X.prod ≤ 177148 * succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 177148 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 64 * 177147 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 177148 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 177147 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hcl : ∀ p ∈ P, ¬ 67 ∣ p + 1 ∧ ¬ 661 ∣ p + 1
  led : ¬ 3 ^ 12 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h67 : c ≠ 67) (h661 : c ≠ 661)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h67, h661⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

/-- A closed prime is not the open child of a simple prime. -/
theorem ne_closed {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p c : ℕ} (hp : p ∈ P) (hc : c ∣ p + 1) :
    c ≠ 67 ∧ c ≠ 661 := by
  obtain ⟨h67, h661⟩ := C.hcl p hp
  exact ⟨fun e => h67 (e ▸ hc), fun e => h661 (e ▸ hc)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

/-- What the ledger allows is at most `ledgerLeft X`. -/
theorem ledger_le {X : List ℕ} {c : ℕ} (h : ¬ 3 ^ 12 ∣ 3 ^ c * succProd X) : c ≤ ledgerLeft X := by
  have hc : c ≤ 11 := by
    by_contra hlt
    exact h ((pow_dvd_pow 3 (by omega : 12 ≤ c)).trans (Dvd.intro _ rfl))
  exact Nat.le_findGreatest hc fun h0 => h (Nat.dvd_of_mod_eq_zero h0)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    obtain ⟨h67, h661⟩ := ne_closed C hp hcp
    refine mem_opens hcX h67 h661 fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j ≤ ledgerLeft X := by
    refine ledger_le fun h2 => ?_
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 177147 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 177148 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 177147 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 177147 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (177148 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (177148 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 177148 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (177148 / 177147) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 177148 * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * 177147 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 177148 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 177147 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (177148 / 177147) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (177148 / 177147) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 177148 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 177147 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    obtain ⟨h67, h661⟩ := ne_closed C hqP (hg q).1
    refine mem_opens hcX h67 h661 fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 12 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X :=
    ledger_le hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (177148 / 177147) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (177148 / 177147) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (177148 / 177147) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (177148 / 177147) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (177148 / 177147) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (177148 / 177147) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Search trees as data, and their checker.

/-- A search tree: `U` and `L` are the two contradictions, `W N' F t` moves the closure to `N'` (with the factors
`F`) and goes on with `t`, `B y t1 t2` splits on whether `y` is a simple prime. -/
inductive T where
  | U : T
  | L : T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T

/-- The checker of a tree at the state `X`, `Y`, `N`. -/
def chk : T → List ℕ → List ℕ → ℕ → Bool
  | T.U, X, _, _ => upOk X
  | T.L, X, _, N => lowOk X N
  | T.W N' F t, X, Y, N => winOk X Y F N N' && chk t X Y N'
  | T.B y t1 t2, X, Y, N => decide (y ∉ X) && chk t1 (y :: X) Y N && chk t2 X (y :: Y) N

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P X Y N → False
  | T.U, _, _, _, h, hs => up_kill C hs h
  | T.L, _, _, _, h, hs => low_kill C hs h
  | T.W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | T.B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)



set_option maxHeartbeats 0

theorem noB66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [367,211,127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 257) : False := sound C (.B 421 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23,29] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23,29] (.W 2049 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23,29] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23,29] (.W 2049 [3,5,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,23,29] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,23,29] (.W 1951 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,23,29] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,23,29] (.W 1951 [3,5,23] .L)))))) (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,7,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,7,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,7,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,7,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,23] (.W 1951 [3,5,7,19,23] .L)) (.W 1025 [3,5,23] (.W 1951 [3,5,7,23] .L))) (.B 751 (.W 1025 [3,5,23] (.W 1951 [3,5,7,19,23] .L)) (.W 1025 [3,5,23] (.W 1951 [3,5,7,23] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [367,19,29,79] 257) : False := sound C (.B 421 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23,29] (.W 1471 [3,5,19,23] .L)) (.W 1025 [3,5,7,23,29] (.W 1471 [3,5,23] .L)))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,23,29] (.W 1471 [3,5,19,23] .L)) (.W 1025 [3,5,23,29] (.W 1471 [3,5,23] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] (.W 1471 [3,5,7,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1471 [3,5,7,23] .L)))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L))))) _ _ _ (by decide +kernel) hs

theorem noB100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 257) : False := by
  by_cases hz : 367 ∈ P
  · exact noB66 C (incl hs hz (by decide))
  · exact noB99 C (excl hs hz)

theorem noB101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 129) : False := noB100 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [211,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 129) : False := by
  by_cases hz : 211 ∈ P
  · exact noB101 C (incl hs hz (by decide))
  · exact noB142 C (excl hs hz)

theorem noB144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 65) : False := noB143 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [127,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 211 (.W 257 [3,5,11] (.B 367 (.B 421 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,7,23,29] .L) (.W 1025 [3,7,23,29] .L)) (.B 751 (.W 1025 [3,7,23,29] .L) (.W 1025 [3,7,23,29] .L)))) (.W 513 [3,7] (.W 733 [3,23,29] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] (.W 733 [3,23] .L)))) (.B 421 (.B 487 (.W 513 [3,7] (.W 751 [3,7,23,29] .L)) (.W 513 [3,7] (.W 751 [3,23,29] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,7,23] .L)) (.W 513 [3,7] (.W 751 [3,23] .L)))))) (.W 257 [3,5,11] (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] (.W 733 [3,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,7,23] .L)) (.W 513 [3,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB144 C (incl hs hz (by decide))
  · exact noB202 C (excl hs hz)

theorem noB204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 33) : False := noB203 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,47,43,31,23,11,5,7,17,67,83,331,661] [61,19,29,79] 33) : False := sound C (.W 65 [3] (.B 127 (.W 129 [3,5,7] (.B 211 (.W 257 [3,5,11,13] (.B 367 (.B 421 (.W 513 [3,7] (.W 733 [3,5,23,29] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L))) (.B 421 (.W 513 [3,7] (.W 751 [3,5,23,29] .L)) (.W 513 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L))))) (.W 129 [3,5,7] (.B 211 (.W 257 [3,5,11,13] (.B 367 (.W 421 [3,7] .L) (.W 421 [3,7] .L))) (.W 257 [3,5,11,13] (.W 367 [3,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB204 C (incl hs hz (by decide))
  · exact noB240 C (excl hs hz)

theorem noB284 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [59,19,29,79] 129) : False := sound C (.B 211 (.W 257 [3,11] (.B 421 (.B 487 (.W 513 [3,7,11] (.B 547 (.B 751 (.W 859 [3,5,7,29] .L) (.W 859 [3,5,7,29] .L)) (.W 751 [3,5,7,29] .L))) (.W 513 [3,7,11] (.B 547 (.W 751 [3,5,29] .L) (.W 751 [3,5,29] .L)))) (.B 487 (.W 513 [3,7,11] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))))) (.W 257 [3,11] (.B 487 (.W 513 [3,7,11] (.B 547 (.W 751 [3,5,7,23] .L) (.W 751 [3,5,7,23] .L))) (.W 513 [3,7,11] (.W 547 [3,5,7,23] .L))))) _ _ _ (by decide +kernel) hs

theorem noB331 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,211,191,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,59,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,11,29] .L) (.W 1025 [3,5,7,11,29] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,11,29] .L) (.W 1025 [3,5,7,11,29] .L)))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,29] .L) (.W 1025 [3,5,7,29] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,29] .L) (.W 1025 [3,5,7,29] .L))))) (.B 457 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,11] .L) (.W 1025 [3,5,7,11] .L))) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB408 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,191,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [229,137,59,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 367 (.B 421 (.B 487 (.W 513 [3,7,11] (.B 733 (.B 751 (.B 859 (.W 1025 [3,5,7,29] .L) (.W 1025 [3,5,7,29] .L)) (.B 859 (.W 1025 [3,5,7,29] .L) (.W 1025 [3,5,7,29] .L))) (.B 751 (.B 859 (.W 1025 [3,5,7,29] .L) (.W 1025 [3,5,7,29] .L)) (.W 859 [3,5,7,29] .L)))) (.W 513 [3,7,11] (.B 733 (.B 751 (.B 859 (.W 1025 [3,5,7,29] .L) (.W 1025 [3,5,7,29] .L)) (.W 859 [3,5,7,29] .L)) (.B 751 (.W 859 [3,5,7,29] .L) (.W 859 [3,5,7,29] .L))))) (.B 487 (.W 513 [3,7,11] (.B 733 (.B 751 (.B 859 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L)) (.W 859 [3,5,7] .L)) (.B 751 (.W 859 [3,5,7] .L) (.W 859 [3,5,7] .L)))) (.W 513 [3,7,11] (.W 733 [3,5,7] .L)))) (.B 421 (.B 487 (.W 513 [3,7,11] (.B 751 (.W 859 [3,5,7,29] .L) (.W 859 [3,5,7,29] .L))) (.W 513 [3,7,11] (.W 751 [3,5,7,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7] .L)) (.W 513 [3,7,11] (.W 751 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB409 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,191,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,59,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB331 C (incl hs hz (by decide))
  · exact noB408 C (excl hs hz)

theorem noB442 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [211,137,59,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,11] (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L))))) (.W 257 [3,11] (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7,11] (.W 751 [3,5,7,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB443 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,59,19,29,79] 129) : False := by
  by_cases hz : 211 ∈ P
  · exact noB409 C (incl hs hz (by decide))
  · exact noB442 C (excl hs hz)

theorem noB477 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,229,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,59,19,29,79] 257) : False := sound C (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,11,29] .L) (.W 1025 [3,5,7,11,29] .L))) (.W 513 [3,7] (.W 751 [3,5,11,29] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,29] .L)) (.W 513 [3,7] (.W 751 [3,5,29] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB508 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,229,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,59,19,29,79] 257) : False := sound C (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11,29] .L)) (.W 513 [3,7] (.W 1025 [3,5,11,29] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,29] .L)) (.W 513 [3,7] (.W 1025 [3,5,29] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB598 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,59,19,29,79] 257) : False := sound C (.B 383 (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,11,29] .L) (.W 1025 [3,5,7,11,29] .L))) (.W 513 [3,7] (.W 751 [3,5,11,29] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,29] .L)) (.W 513 [3,7] (.W 751 [3,5,29] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))))) (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7,11,29] .L) (.W 751 [3,5,7,11,13,29] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,11,29] .L) (.W 751 [3,5,11,13,17,29] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7,29] .L) (.W 751 [3,5,7,13,29] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,29] .L) (.W 751 [3,5,13,17,29] .L))))) (.B 457 (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,11] .L) (.W 751 [3,5,11,13,17] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5] .L) (.W 751 [3,5,13,17] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB599 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,59,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB508 C (incl hs hz (by decide))
  · exact noB598 C (excl hs hz)

theorem noB600 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,59,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB477 C (incl hs hz (by decide))
  · exact noB599 C (excl hs hz)

theorem noB601 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,59,19,29,79] 129) : False := noB600 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB633 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,137,59,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 367 (.B 421 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,29] .L)) (.W 513 [3,7] (.W 733 [3,5,29] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L)))) (.B 421 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,29] .L)) (.W 513 [3,7] (.W 751 [3,5,29] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB664 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,137,59,19,29,79] 257) : False := sound C (.B 367 (.B 421 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,29] .L)) (.W 513 [3,7,11] (.W 733 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L)))) (.B 421 (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7,29] .L)) (.W 513 [3,7,11] (.W 751 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7] .L)) (.W 513 [3,7,11] (.W 751 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB695 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,229,191,137,59,19,29,79] 257) : False := sound C (.B 367 (.B 421 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,29] .L)) (.W 513 [3,7,11] (.W 733 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L)))) (.B 421 (.B 487 (.W 513 [3,7,11] (.W 859 [3,5,7,29] .L)) (.W 513 [3,7,11] (.W 859 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 859 [3,5,7] .L)) (.W 513 [3,7,11] (.W 859 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB763 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [367,211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,229,191,137,59,19,29,79] 257) : False := sound C (.B 383 (.B 421 (.B 487 (.W 513 [3,7,11] (.B 733 (.B 751 (.W 859 [3,5,7,29] .L) (.W 859 [3,5,7,29] .L)) (.B 751 (.W 859 [3,5,7,29] .L) (.W 859 [3,5,7,29] .L)))) (.W 513 [3,7,11] (.W 733 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L)))) (.B 421 (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,29] .L)) (.W 513 [3,7] (.W 733 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.B 563 (.W 733 [3,5,7,29] .L) (.W 733 [3,5,7,13,29] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 733 [3,5,29] .L) (.W 733 [3,5,7,13,17,29] .L))))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7,11] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 733 [3,5] .L) (.W 733 [3,5,7,13,17] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB819 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [367,281,257,239,229,191,137,59,19,29,79] 257) : False := sound C (.B 383 (.B 421 (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7,29] .L)) (.W 513 [3,7,11] (.W 751 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7] .L)) (.W 513 [3,7,11] (.W 751 [3,5] .L)))) (.B 421 (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,29] .L)) (.W 513 [3,7] (.W 751 [3,5,29] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 859 [3,5,7,29] .L) (.W 751 [3,5,7,13,19,29] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 859 [3,5,29] .L) (.W 751 [3,5,7,13,17,19,29] .L))))) (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 859 [3,5,7] .L) (.W 751 [3,5,7,13,19] .L))) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,19] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB820 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,229,191,137,59,19,29,79] 257) : False := by
  by_cases hz : 367 ∈ P
  · exact noB763 C (incl hs hz (by decide))
  · exact noB819 C (excl hs hz)

theorem noB821 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,229,191,137,59,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB695 C (incl hs hz (by decide))
  · exact noB820 C (excl hs hz)

theorem noB822 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,137,59,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB664 C (incl hs hz (by decide))
  · exact noB821 C (excl hs hz)

theorem noB823 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,137,59,19,29,79] 129) : False := noB822 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB824 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,137,59,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB633 C (incl hs hz (by decide))
  · exact noB823 C (excl hs hz)

theorem noB825 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,59,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB601 C (incl hs hz (by decide))
  · exact noB824 C (excl hs hz)

theorem noB897 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [211,191,137,59,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 257 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] .L))) (.B 281 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] .L))) (.B 317 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,11] .L))) (.W 487 [3,7] .L)) (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 563 [3,5,7,11,13] .L)) (.W 513 [3,5,7] (.W 563 [3,5,7,11,13,17] .L))) (.B 487 (.W 513 [3,7] (.W 563 [3,5,7,13] .L)) (.W 513 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB991 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [229,211,191,137,59,19,29,79] 129) : False := sound C (.B 239 (.W 257 [3,11] (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] .L)))) (.W 257 [3,11] (.B 257 (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7,11] .L))) (.B 281 (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L))) (.W 487 [3,7,11] .L)) (.B 317 (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L))) (.W 487 [3,7,11] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7,11] (.W 733 [3,5,7,23] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,7,11] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,23] .L))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7,11] (.W 751 [3,5,7,23] .L))) (.B 479 (.W 487 [3,7] .L) (.B 487 (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7,11] .L)))))))))) _ _ _ (by decide +kernel) hs

theorem noB992 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [211,191,137,59,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB897 C (incl hs hz (by decide))
  · exact noB991 C (excl hs hz)

theorem noB993 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,59,19,29,79] 129) : False := by
  by_cases hz : 211 ∈ P
  · exact noB825 C (incl hs hz (by decide))
  · exact noB992 C (excl hs hz)

theorem noB994 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,59,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB443 C (incl hs hz (by decide))
  · exact noB993 C (excl hs hz)

theorem noB995 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [59,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB284 C (incl hs hz (by decide))
  · exact noB994 C (excl hs hz)

theorem noB996 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [59,19,29,79] 65) : False := noB995 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB1006 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [127,59,19,29,79] 129) : False := sound C (.B 211 (.W 257 [3,11] (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))) (.W 257 [3,11] (.W 487 [3,7,11] .L))) _ _ _ (by decide +kernel) hs

theorem noB1068 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,59,19,29,79] 129) : False := sound C (.B 211 (.B 229 (.W 257 [3,11] (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,7,11,29] .L)) (.W 513 [3,7] (.W 751 [3,7,11,29] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,7,29] .L)) (.W 513 [3,7] .L))) (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,7,11] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)))) (.W 257 [3,11] (.B 367 (.B 421 (.B 487 (.W 513 [3,7,11] (.W 733 [3,7,29] .L)) (.W 513 [3,7,11] (.W 733 [3,7,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 733 [3,7] .L)) (.W 513 [3,7,11] .L))) (.B 421 (.B 487 (.W 513 [3,7,11] (.W 751 [3,7,29] .L)) (.W 513 [3,7,11] .L)) (.W 487 [3,7,11] .L))))) (.B 229 (.W 257 [3,11] (.W 457 [3,7] .L)) (.W 257 [3,11] (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB1144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,127,59,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,11] (.B 257 (.W 421 [3,7] .L) (.B 281 (.W 421 [7] .L) (.B 383 (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,7,11,29] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)) (.W 457 [3,7] .L)) (.W 421 [3,5,7] .L))))) (.B 239 (.W 257 [3,11] (.B 367 (.B 421 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.W 421 [3,7] .L))) (.W 257 [3,11] (.B 257 (.B 367 (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.W 421 [3,7,11] .L)) (.B 281 (.B 367 (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.W 421 [3,7,11] .L)) (.B 367 (.B 383 (.B 421 (.B 487 (.W 513 [3,7,11] (.W 733 [3,7,29] .L)) (.W 513 [3,7,11] .L)) (.W 487 [3,7,11] .L)) (.B 421 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L))) (.B 383 (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.W 421 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB1179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [211,191,137,127,59,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,11] (.B 257 (.W 457 [3,7] .L) (.B 281 (.W 457 [3,7] .L) (.B 317 (.W 457 [3,7] .L) (.W 383 [3,5,7] .L))))) (.B 239 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,7,11] .L) (.B 317 (.W 367 [3,7,11] .L) (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.W 383 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB1180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,127,59,19,29,79] 129) : False := by
  by_cases hz : 211 ∈ P
  · exact noB1144 C (incl hs hz (by decide))
  · exact noB1179 C (excl hs hz)

theorem noB1181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,59,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB1068 C (incl hs hz (by decide))
  · exact noB1180 C (excl hs hz)

theorem noB1182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [127,59,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB1006 C (incl hs hz (by decide))
  · exact noB1181 C (excl hs hz)

theorem noB1183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [127,59,19,29,79] 65) : False := noB1182 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB1184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [59,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB996 C (incl hs hz (by decide))
  · exact noB1183 C (excl hs hz)

theorem noB1185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,23,11,5,7,17,67,83,331,661] [59,19,29,79] 33) : False := noB1184 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB1192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,53,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,19,29,79] 129) : False := sound C (.B 211 (.W 257 [3,11,13] (.W 421 [3,7,11] .L)) (.W 257 [3,11,13] (.W 513 [3,7,11] .L))) _ _ _ (by decide +kernel) hs

theorem noB1222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,61,59,19,29,79] 129) : False := sound C (.B 211 (.B 229 (.W 257 [3,11,13] (.B 421 (.W 457 [3,7] .L) (.W 457 [3,7] .L))) (.W 257 [3,11,13] (.B 367 (.B 421 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.B 421 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L))))) (.B 229 (.W 257 [3,11,13] (.W 457 [3,7] .L)) (.W 257 [3,11,13] (.B 367 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB1296 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,53,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,61,59,19,29,79] 129) : False := sound C (.B 211 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 421 [3,7] .L) (.B 281 (.W 421 [3,7] .L) (.W 383 [3,7] .L)))) (.B 239 (.W 257 [3,11,13] (.B 367 (.W 421 [3,7] .L) (.W 421 [3,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.B 367 (.W 421 [3,7,11] .L) (.W 421 [3,7,11] .L)) (.B 281 (.B 367 (.W 421 [3,7,11] .L) (.W 421 [3,7,11] .L)) (.B 367 (.B 383 (.B 421 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.W 421 [3,7,11] .L)) (.B 383 (.W 421 [3,7,11] .L) (.W 421 [3,5,7,11] .L)))))))) (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 457 [3,7] .L) (.B 281 (.W 457 [3,7] .L) (.B 317 (.W 457 [3,7] .L) (.W 383 [3,7] .L))))) (.B 239 (.W 257 [3,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,7,11] .L) (.B 317 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB1297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,53,47,43,31,23,11,5,7,17,67,83,331,661] [137,61,59,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB1222 C (incl hs hz (by decide))
  · exact noB1296 C (excl hs hz)

theorem noB1298 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,53,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB1192 C (incl hs hz (by decide))
  · exact noB1297 C (excl hs hz)

theorem noB1299 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,53,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,19,29,79] 65) : False := noB1298 C (extend (F := [3,5,7]) C hs (by decide +kernel))

theorem noB1364 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,23,11,5,7,17,67,83,331,661] [127,61,59,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.B 211 (.W 257 [3,11,13] (.W 421 [3,7,11] .L)) (.W 257 [3,11,13] (.W 513 [3,7,11] .L))) (.B 191 (.B 211 (.B 229 (.W 257 [3,11,13] (.W 421 [3,7] .L)) (.W 257 [3,11,13] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,11,13] (.W 457 [3,7] .L)) (.W 257 [3,11,13] (.W 367 [3,7,11] .L)))) (.B 211 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 421 [3,7] .L) (.B 281 (.W 421 [3,7] .L) (.W 383 [3,7] .L)))) (.B 239 (.W 257 [3,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L)))))) (.B 229 (.W 257 [3,5,11,13] (.B 257 .L (.W 281 [3,7] .L))) (.B 239 (.W 257 [3,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7,11] .L) (.W 281 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB1365 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB1299 C (incl hs hz (by decide))
  · exact noB1364 C (excl hs hz)


theorem noB1366 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,19,29,79] 33) : False := noB1365 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB1367 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,23,11,5,7,17,67,83,331,661] [59,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB1185 C (incl hs hz (by decide))
  · exact noB1366 C (excl hs hz)

theorem noB1368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB241 C (incl hs hz (by decide))
  · exact noB1367 C (excl hs hz)

theorem noB1444 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 283 (.B 487 (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,7,23] (.B 1093 (.W 2049 [3,5,19,23] .L) (.W 2049 [3,5,19,23] .L))) (.W 1025 [3,5,7,23] (.B 1093 (.W 2049 [3,5,23] .L) (.W 2049 [3,5,23] .L)))) (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,23] .L))))) (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,23] (.B 1093 (.W 1951 [3,5,19,23] .L) (.W 1951 [3,5,19,23] .L))) (.W 1025 [3,5,23] (.B 1093 (.W 1951 [3,5,23] .L) (.W 1951 [3,5,23] .L)))) (.B 751 (.W 1025 [3,5,23] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,23] .L))))) (.B 487 (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,7,23] (.B 1093 (.W 2049 [3,5,19,23] .L) (.W 2049 [3,5,19,23] .L))) (.W 1025 [3,5,7,23] (.W 1093 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)) (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB1541 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1951 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1951 [3,5,23] .L)))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] (.W 1471 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1471 [3,5,23] .L)))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] (.W 1471 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] .L))))) (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1951 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 1951 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB1542 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,53,19,29,79] 129) : False := noB1541 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB1626 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,13,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,5,13,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,13,19,23] .L)) (.W 1025 [3,5,7,23] (.W 2049 [3,13,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,23] (.W 1951 [3,5,13,19,23] .L)) (.W 1025 [3,5,23] (.W 1951 [3,5,13,23] .L))) (.B 751 (.W 1025 [3,5,23] (.W 1951 [3,13,19,23] .L)) (.W 1025 [3,5,23] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L))))) (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 2049 [3,5,13,19,23] .L)) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)) (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.W 751 [3,5,23] .L))))) _ _ _ (by decide +kernel) hs

theorem noB1675 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.W 1025 [3,5,7,23] (.B 1123 (.W 2049 [3,5,23] .L) (.W 2049 [3,5,23] .L))) (.W 1025 [3,5,7,23] (.W 1123 [3,5,23] .L)))) (.W 513 [3,7] (.B 733 (.W 1025 [3,5,23] (.W 1123 [3,5,23] .L)) (.W 1025 [3,5,23] .L)))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,23] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 733 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,23] .L))))) _ _ _ (by decide +kernel) hs

theorem noB1719 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [353,283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,53,19,29,79] 257) : False := sound C (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7] (.W 2049 [3,5,17,19,23] .L)) (.W 1025 [3,5,7] (.W 2049 [3,5,17,23] .L))) (.B 751 (.W 1025 [3,5,7] (.W 2049 [3,5,17,19,23] .L)) (.W 1025 [3,5,7] (.W 2049 [3,5,17,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5] (.W 1951 [3,5,17,19,23] .L)) (.W 1025 [3,5] .L)) (.B 751 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB1751 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [383,367,283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [353,281,257,191,137,53,19,29,79] 257) : False := sound C (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 1531 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1531 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,7,23] (.W 1531 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] (.W 1531 [3,5,23] .L))))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,23] (.W 1531 [3,5,19,23] .L)) (.W 1025 [3,5,23] (.W 1531 [3,5,23] .L))) (.B 751 (.W 1025 [3,5,23] (.W 1531 [3,5,19,23] .L)) (.W 1025 [3,5,23] .L))))) _ _ _ (by decide +kernel) hs

theorem noB1824 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [367,283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [383,353,281,257,191,137,53,19,29,79] 257) : False := sound C (.B 487 (.W 513 [3,7] (.B 563 (.B 733 (.W 1025 [3,5,7,23] (.W 2049 [3,5,23] .L)) (.W 1025 [3,5,7,23] .L)) (.B 733 (.B 751 (.B 761 (.W 1025 [3,5,7,23] (.W 2049 [3,5,19,23] .L)) (.W 1025 [3,5,7,13,23] (.B 1031 (.W 2049 [3,5,19,23] .L) (.W 1523 [3,5,19,23] .L)))) (.B 761 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,13,23] (.B 1031 .L (.W 1523 [3,5,7,23] .L))))) (.B 751 (.B 761 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,13,23] (.B 1031 .L (.W 1523 [3,5,19,23] .L)))) (.B 761 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,13,23] .L)))))) (.W 513 [3,5,7] (.B 563 (.B 733 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)) (.B 733 (.B 751 (.B 761 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,7,13,17,23] .L)) (.B 761 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,7,13,17,23] .L))) (.B 751 (.B 761 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,7,13,17,23] .L)) (.B 761 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,7,13,17,23] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB1825 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [367,283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [353,281,257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 383 ∈ P
  · exact noB1751 C (incl hs hz (by decide))
  · exact noB1824 C (excl hs hz)

theorem noB1871 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [367,353,281,257,191,137,53,19,29,79] 257) : False := sound C (.B 383 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] (.W 1471 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.B 751 (.B 761 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,13,19,23] .L)) (.B 761 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,13,19,23] .L))))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,23] .L) (.B 751 (.B 761 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,7,13,17,19,23] .L)) (.B 761 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,7,13,17,19,23] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB1872 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [353,281,257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 367 ∈ P
  · exact noB1825 C (incl hs hz (by decide))
  · exact noB1871 C (excl hs hz)

theorem noB1873 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [283,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 353 ∈ P
  · exact noB1719 C (incl hs hz (by decide))
  · exact noB1872 C (excl hs hz)

theorem noB1909 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [353,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [283,281,257,191,137,53,19,29,79] 257) : False := sound C (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L)) (.B 751 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L)))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L)) (.B 751 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L))))) (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L))) (.W 513 [3,7] (.W 751 [3,5] .L)))) _ _ _ (by decide +kernel) hs

theorem noB1997 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [367,127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [353,283,281,257,191,137,53,19,29,79] 257) : False := sound C (.B 383 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] (.W 1531 [3,5,19,23] .L)) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)) (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L))))) (.B 487 (.W 513 [3,5,7] (.B 563 (.B 733 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.B 733 (.B 751 (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L)) (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L))) (.B 751 (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L)) (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L)))))) (.W 513 [3,5,7] (.B 563 (.B 733 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)) (.B 733 (.B 751 (.B 761 (.W 1025 [3,23] .L) (.W 1025 [3,5,7,13,17,23] .L)) (.B 761 (.W 1025 [3,23] .L) (.W 1025 [3,5,7,13,17,23] .L))) (.B 751 (.B 761 (.W 1025 [3,23] .L) (.W 1025 [3,5,7,13,17,23] .L)) (.B 761 (.W 1025 [3,23] .L) (.W 1025 [3,5,7,13,17,23] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB2030 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [367,353,283,281,257,191,137,53,19,29,79] 257) : False := sound C (.B 383 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 751 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.B 751 (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,19,23] .L)) (.W 761 [3,5,7,13,19,23] .L)))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,23] .L) (.W 751 [3,5,7,13,17,19,23] .L))))) _ _ _ (by decide +kernel) hs

theorem noB2031 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [353,283,281,257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 367 ∈ P
  · exact noB1997 C (incl hs hz (by decide))
  · exact noB2030 C (excl hs hz)

theorem noB2032 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [283,281,257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 353 ∈ P
  · exact noB1909 C (incl hs hz (by decide))
  · exact noB2031 C (excl hs hz)

theorem noB2033 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 283 ∈ P
  · exact noB1873 C (incl hs hz (by decide))
  · exact noB2032 C (excl hs hz)

theorem noB2034 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB1675 C (incl hs hz (by decide))
  · exact noB2033 C (excl hs hz)

theorem noB2035 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB1626 C (incl hs hz (by decide))
  · exact noB2034 C (excl hs hz)

theorem noB2036 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,53,19,29,79] 129) : False := noB2035 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB2037 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB1542 C (incl hs hz (by decide))
  · exact noB2036 C (excl hs hz)

theorem noB2038 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB1444 C (incl hs hz (by decide))
  · exact noB2037 C (excl hs hz)

theorem noB2039 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 65) : False := noB2038 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB2067 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 283 (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7,23] .L) (.W 751 [3,5,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5,23] .L) (.W 751 [3,5,23] .L)))) (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,7,23] .L) (.W 751 [3,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,23] .L) (.W 751 [3,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7] (.W 751 [3,5,7,23] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] (.W 733 [3,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,7,23] .L)) (.W 513 [3,7] (.W 751 [3,7,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,127,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7] (.W 751 [3,5,23] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] (.W 733 [3,23] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,7,23] .L)) (.W 513 [3,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB2168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,127,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,23] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] (.W 733 [3,23] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,7,23] .L)) (.W 513 [3,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB2224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [283,71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,127,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L)))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,23] .L) (.W 733 [3,5,7,13,17,23] .L))))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7] (.W 751 [3,5,23] .L))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2268 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [283,281,257,191,137,127,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,7] .L)) (.W 513 [3,7] (.W 733 [3] .L))) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] (.W 733 [3,23] .L))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 733 [3,7,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,7,23] .L)) (.W 513 [3,7] (.W 751 [3,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB2269 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,127,53,19,29,79] 257) : False := by
  by_cases hz : 283 ∈ P
  · exact noB2224 C (incl hs hz (by decide))
  · exact noB2268 C (excl hs hz)

theorem noB2270 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,127,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB2168 C (incl hs hz (by decide))
  · exact noB2269 C (excl hs hz)

theorem noB2271 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,127,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB2138 C (incl hs hz (by decide))
  · exact noB2270 C (excl hs hz)

theorem noB2272 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,127,53,19,29,79] 129) : False := noB2271 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB2273 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB2108 C (incl hs hz (by decide))
  · exact noB2272 C (excl hs hz)

theorem noB2274 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB2067 C (incl hs hz (by decide))
  · exact noB2273 C (excl hs hz)

theorem noB2275 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,53,19,29,79] 65) : False := noB2274 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB2276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB2039 C (incl hs hz (by decide))
  · exact noB2275 C (excl hs hz)

theorem noB2301 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [71,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.W 257 [3,5,11] (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7] (.W 751 [3,5,23] .L)))))) (.W 129 [3,5,7,11] (.W 257 [3,5,11] (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB2317 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,191,137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 257) : False := sound C (.B 487 (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.W 751 [3,5,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5,7,23] .L) (.W 751 [3,5,7,23] .L)))) _ _ _ (by decide +kernel) hs

theorem noB2405 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,107,71,53,19,29,79] 257) : False := sound C (.B 281 (.B 487 (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.B 353 (.B 487 (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L)) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.B 547 (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.W 751 [3,5,7,23] .L)))) (.B 487 (.W 513 [3,7] (.B 547 (.B 563 (.W 1025 [3,5,7,23] .L) (.B 751 (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L)) (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L)))) (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,23] .L)))) (.W 513 [3,5,7] (.B 547 (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,17,23] .L)) (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,17,23] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB2406 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB2317 C (incl hs hz (by decide))
  · exact noB2405 C (excl hs hz)

theorem noB2407 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 129) : False := noB2406 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB2474 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,107,71,53,19,29,79] 257) : False := sound C (.B 281 (.B 487 (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)))) (.B 353 (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7,23] .L) (.W 751 [3,5,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5,23] .L) (.W 751 [3,5,23] .L)))) (.B 487 (.W 513 [3,7] (.B 547 (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,23] .L)) (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,23] .L)))) (.W 513 [3,5,7] (.B 547 (.B 563 (.W 1025 [3,5,23] .L) (.W 751 [3,5,7,13,17,23] .L)) (.B 563 (.W 1025 [3,5,23] .L) (.W 751 [3,5,7,13,17,23] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB2515 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 487 (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L))) (.W 513 [3,7] (.B 547 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.B 547 (.W 1025 [3,5,23] .L) (.W 1025 [3,5,23] .L)))) (.B 487 (.W 513 [3,7] (.B 547 (.W 761 [3,5,7,13,23] .L) (.W 761 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.B 547 (.W 761 [3,5,7,13,17,23] .L) (.W 761 [3,5,7,13,17,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2603 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 383 (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))) (.B 487 (.W 513 [3,7] (.B 547 (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13] .L)) (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13] .L)))) (.W 513 [3,5,7] (.B 547 (.B 563 (.W 1025 [3,5] .L) (.W 751 [3,5,13,17] .L)) (.W 563 [3,5,13,17] .L))))) (.B 383 (.B 487 (.W 513 [3,7] (.B 547 (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,23] .L)) (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,23] .L)))) (.W 513 [3,5,7] (.B 547 (.B 563 (.W 1025 [3,5,23] .L) (.W 751 [3,5,7,13,17,23] .L)) (.B 563 (.W 1025 [3,5,23] .L) (.W 751 [3,5,7,13,17,23] .L))))) (.B 487 (.W 513 [3,7] (.B 547 (.B 563 (.W 761 [3,5,7,13,23] .L) (.W 751 [3,5,7,13,23] .L)) (.B 563 (.W 761 [3,5,7,13,23] .L) (.W 751 [3,5,7,13,23] .L)))) (.W 513 [3,5,7] (.B 547 (.B 563 (.W 761 [3,5,7,13,17,23] .L) (.W 751 [3,5,7,13,17,23] .L)) (.B 563 (.W 761 [3,5,7,13,17,23] .L) (.W 751 [3,5,7,13,17,23] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB2604 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB2515 C (incl hs hz (by decide))
  · exact noB2603 C (excl hs hz)

theorem noB2605 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB2474 C (incl hs hz (by decide))
  · exact noB2604 C (excl hs hz)

theorem noB2606 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,107,71,53,19,29,79] 129) : False := noB2605 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB2607 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB2407 C (incl hs hz (by decide))
  · exact noB2606 C (excl hs hz)

theorem noB2691 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,71,53,19,29,79] 257) : False := sound C (.B 281 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)))) (.B 353 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)) (.B 751 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L)))) (.W 513 [3,7] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,7,23] .L) (.W 733 [3,5,7,13,17,23] .L))))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,23] .L)) (.W 513 [3,7] (.W 751 [3,5,7,23] .L))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,17,19,23] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB2741 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,137,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5,7] .L)))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 733 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] (.W 761 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2790 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [353,191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,137,107,71,53,19,29,79] 257) : False := sound C (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 733 (.B 751 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L)) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13,17] .L))))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13,19] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13,17,19] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2857 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [353,281,257,137,107,71,53,19,29,79] 257) : False := sound C (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,23] .L) (.B 733 (.B 751 (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L)) (.B 761 (.W 1025 [3,7,23] .L) (.W 1025 [3,5,7,13,23] .L))) (.W 751 [3,5,7,13,23] .L)))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,7,23] .L) (.W 733 [3,5,7,13,17,23] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,13,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,7,13,17,23] .L) (.W 733 [3,5,7,13,17,23] .L))))) (.B 383 (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,17,19,23] .L)))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 761 [3,5,7,13,19,23] .L) (.W 751 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 761 [3,5,7,13,17,19,23] .L) (.W 751 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2858 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,137,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 353 ∈ P
  · exact noB2790 C (incl hs hz (by decide))
  · exact noB2857 C (excl hs hz)

theorem noB2859 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,137,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB2741 C (incl hs hz (by decide))
  · exact noB2858 C (excl hs hz)

theorem noB2860 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB2691 C (incl hs hz (by decide))
  · exact noB2859 C (excl hs hz)


theorem noB2861 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,71,53,19,29,79] 129) : False := noB2860 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB2907 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,257,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] .L))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] (.W 761 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2984 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,191,137,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7] (.W 563 [3,5,13,17] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19] .L)) (.W 513 [3,5,7] .L)))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,23] .L) (.W 733 [3,5,7,13,17,23] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,13,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,23] .L) (.W 751 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,19,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB2985 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB2907 C (incl hs hz (by decide))
  · exact noB2984 C (excl hs hz)

theorem noB3047 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13] .L)) (.W 513 [3,5,7] (.W 733 [3,5,13,17] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L))) (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,13,19] .L)) (.W 513 [3,5,7] .L)))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7,13,17,23] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] (.W 761 [3,5,7,13,17,19,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] (.W 761 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB3139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,137,107,71,53,19,29,79] 257) : False := sound C (.B 353 (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5] .L) (.W 733 [3,5,13,17] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,13] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7] (.W 563 [3,5,13,17] .L)))) (.B 383 (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13,19] .L))) (.W 513 [3,5,7] (.W 563 [3,5,13,17,19] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19] .L)) (.W 513 [3,5,7] .L)))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,13,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5,7,13,17,23] .L) (.W 733 [3,5,7,13,17,23] .L)))) (.B 431 (.W 487 [3,7] .L) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7,13,23] .L) (.W 733 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,23] .L))))) (.B 383 (.B 487 (.W 513 [3,5,7] (.B 563 (.W 761 [3,5,7,13,19,23] .L) (.W 751 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,19,23] .L))) (.B 431 (.W 487 [3,7] .L) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,19,23] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,137,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB3047 C (incl hs hz (by decide))
  · exact noB3139 C (excl hs hz)

theorem noB3141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,107,71,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB2985 C (incl hs hz (by decide))
  · exact noB3140 C (excl hs hz)

theorem noB3142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,107,71,53,19,29,79] 129) : False := noB3141 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB3143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,71,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB2861 C (incl hs hz (by decide))
  · exact noB3142 C (excl hs hz)

theorem noB3144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB2607 C (incl hs hz (by decide))
  · exact noB3143 C (excl hs hz)

theorem noB3145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 65) : False := noB3144 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB3198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,71,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11] (.B 257 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.B 353 (.W 487 [3,7] .L) (.B 383 (.B 487 (.W 513 [3,7] (.W 547 [3,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)))))) (.W 257 [3,5,11] (.B 257 (.B 281 (.W 487 [3,7] .L) (.B 353 (.W 487 [3,7] .L) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))) (.B 281 (.B 353 (.W 487 [3,7] .L) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 353 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,107,71,53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 281 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))))) (.B 281 (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))) (.B 353 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3339 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [191,137,127,107,71,53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 281 (.B 353 (.W 367 [7] .L) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L))) (.B 353 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))) (.B 281 (.B 353 (.W 367 [5,7] .L) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))) (.B 353 (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L)) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 431 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 431 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3340 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,107,71,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB3276 C (incl hs hz (by decide))
  · exact noB3339 C (excl hs hz)

theorem noB3341 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,71,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB3198 C (incl hs hz (by decide))
  · exact noB3340 C (excl hs hz)

theorem noB3342 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,71,53,19,29,79] 65) : False := noB3341 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB3343 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB3145 C (incl hs hz (by decide))
  · exact noB3342 C (excl hs hz)

theorem noB3344 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [71,53,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB2301 C (incl hs hz (by decide))
  · exact noB3343 C (excl hs hz)

theorem noB3345 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB2276 C (incl hs hz (by decide))
  · exact noB3344 C (excl hs hz)

theorem noB3346 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 33) : False := noB3345 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB3436 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,59,47,43,31,23,11,5,7,17,67,83,331,661] [61,53,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,11,13] (.B 283 (.W 513 [3,7] (.W 547 [3,5,23] .L)) (.W 513 [3,7] .L))) (.B 191 (.W 257 [3,5,11,13] (.B 283 (.B 367 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 751 [3,5,7,23] .L))) (.B 367 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.B 367 (.W 513 [3,7] (.W 733 [3,5,23] .L)) (.W 513 [3,7] .L)) (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.B 281 (.B 283 (.B 367 (.W 513 [3,7] (.W 733 [3,5,23] .L)) (.W 513 [3,7] .L)) (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.B 283 (.B 353 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 367 (.B 383 (.W 513 [3,7] (.W 733 [3,5,23] .L)) (.W 513 [3,7] (.W 563 [3,5,7,13,23] .L))) (.B 383 (.W 513 [3,7] (.W 751 [3,5,23] .L)) (.W 513 [3,5,7] .L)))) (.B 353 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 513 [3,5,7] .L)) (.B 383 (.W 513 [3,7] .L) (.W 513 [3,5,7] .L))))))))))) _ _ _ (by decide +kernel) hs

theorem noB3478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,59,47,43,31,23,11,5,7,17,67,83,331,661] [127,61,53,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,11,13] (.B 283 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.B 191 (.W 257 [3,5,11,13] (.B 283 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 281 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 283 (.B 353 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)) (.W 353 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB3479 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,59,47,43,31,23,11,5,7,17,67,83,331,661] [61,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB3436 C (incl hs hz (by decide))
  · exact noB3478 C (excl hs hz)

theorem noB3488 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,59,47,43,31,23,11,5,7,17,67,83,331,661] [71,61,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.W 257 [3,5,11,13] (.W 367 [3,7] .L))) (.W 129 [3,5,7] (.W 257 [3,5,11,13] (.W 367 [3,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB3528 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,61,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11,13] (.B 257 (.W 513 [3,7] .L) (.B 281 (.W 513 [3,7] .L) (.B 353 (.W 513 [3,7] .L) (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 513 [3,7] .L) (.B 353 (.W 513 [3,7] .L) (.W 383 [3,7] .L))) (.B 281 (.B 353 (.W 513 [3,7] .L) (.W 383 [3,7] .L)) (.B 353 (.W 383 [3,7] .L) (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3622 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,59,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,71,61,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 353 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 383 (.W 513 [3,7] .L) (.W 513 [3,5,7] .L))))) (.B 281 (.B 353 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 383 (.W 513 [3,7] .L) (.W 513 [3,5,7] .L)))) (.B 353 (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 383 (.W 513 [3,7] .L) (.W 513 [3,5,7] .L))) (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 383 (.W 513 [3,5,7] .L) (.W 513 [3,5,7] .L))))))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 353 [3,5,7] .L) (.B 353 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.B 281 (.B 353 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 353 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 431 [3,7] .L)) (.W 383 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3623 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,61,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB3528 C (incl hs hz (by decide))
  · exact noB3622 C (excl hs hz)

theorem noB3624 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,61,53,19,29,79] 65) : False := noB3623 C (extend (F := [3,5,7]) C hs (by decide +kernel))

theorem noB3673 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,71,61,53,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,11,13] (.B 257 (.W 513 [3,7] .L) (.B 281 (.W 513 [3,7] .L) (.W 353 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 513 [3,7] .L) (.W 353 [3,7] .L)) (.B 281 (.W 353 [3,7] .L) (.W 353 [3,7] .L))))) (.B 191 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L)) (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)) (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB3674 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,23,11,5,7,17,67,83,331,661] [107,71,61,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB3624 C (incl hs hz (by decide))
  · exact noB3673 C (excl hs hz)

theorem noB3675 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,23,11,5,7,17,67,83,331,661] [71,61,53,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB3488 C (incl hs hz (by decide))
  · exact noB3674 C (excl hs hz)

theorem noB3676 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,23,11,5,7,17,67,83,331,661] [61,53,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB3479 C (incl hs hz (by decide))
  · exact noB3675 C (excl hs hz)

theorem noB3677 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,23,11,5,7,17,67,83,331,661] [61,53,19,29,79] 33) : False := noB3676 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB3678 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB3346 C (incl hs hz (by decide))
  · exact noB3677 C (excl hs hz)

theorem noB3725 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [59,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.W 257 [3,11] (.B 283 (.B 367 (.B 487 (.W 513 [3,5,7] (.W 733 [3,5,7] .L)) (.W 513 [3,5,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,5,7] (.W 751 [3,5,7] .L)) (.W 513 [3,5,7] (.W 751 [3,5] .L)))) (.B 367 (.B 487 (.W 513 [3,5,7] (.W 733 [3,5,7] .L)) (.W 513 [3,5,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,5,7] (.W 751 [3,5,7] .L)) (.W 513 [3,5,7] (.W 751 [3,5] .L))))))) (.W 129 [3,5,7,11] (.W 257 [3,11] (.B 283 (.B 367 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 367 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB3756 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 283 (.B 487 (.W 513 [3,7,11] (.B 547 (.B 751 (.W 859 [3,5,7] .L) (.W 859 [3,5,7] .L)) (.W 751 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L)))) (.B 487 (.W 513 [3,7,11] (.B 547 (.W 709 [3,5,7] .L) (.W 709 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 709 [3,5,7] .L) (.W 709 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB3781 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 283 (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))) (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.W 547 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB3805 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,191,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 487 (.W 513 [3,7,11] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))) (.B 487 (.W 513 [3,7,11] (.B 547 (.W 709 [3,5,7] .L) (.W 709 [3,5,7] .L))) (.W 513 [3,7,11] (.W 547 [3,5] .L)))) _ _ _ (by decide +kernel) hs

theorem noB3829 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,191,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 487 (.W 513 [3,7,11] (.B 547 (.W 859 [3,5,7] .L) (.W 859 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 859 [3,5] .L) (.W 859 [3,5] .L)))) (.B 487 (.W 513 [3,7,11] (.B 547 (.W 709 [3,5,7] .L) (.W 709 [3,5,7] .L))) (.W 513 [3,7,11] (.W 547 [3,5] .L)))) _ _ _ (by decide +kernel) hs

theorem noB3917 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,191,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 383 (.B 487 (.W 513 [3,7,11] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))) (.B 479 (.B 487 (.W 513 [3,7] (.B 547 (.W 751 [3,5,7] .L) (.W 751 [3,5,7] .L))) (.W 513 [3,7] (.B 547 (.W 751 [3,5] .L) (.W 751 [3,5] .L)))) (.B 487 (.W 513 [3,7,11] (.B 547 (.B 563 (.W 859 [3,5,7] .L) (.W 751 [3,5,7,13] .L)) (.B 563 (.W 859 [3,5,7] .L) (.W 751 [3,5,7,13] .L)))) (.W 513 [3,5,7,11] (.B 547 (.B 563 (.W 859 [3,5] .L) (.W 751 [3,5,7,13,17] .L)) (.B 563 (.W 859 [3,5] .L) (.W 751 [3,5,7,13,17] .L))))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.B 547 (.W 709 [3,5,7] .L) (.W 709 [3,5,7] .L))) (.W 513 [3,7,11] (.B 547 (.W 709 [3,5] .L) (.W 709 [3,5] .L)))) (.B 479 (.B 487 (.W 513 [3,7] (.W 547 [3,5,7] .L)) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.B 547 (.B 563 (.W 709 [3,5,7] .L) (.W 709 [3,5,7,13,23] .L)) (.W 563 [3,5,7,13,23] .L))) (.W 513 [3,5,7,11] (.W 547 [3,5,7,13,17,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB3918 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,191,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB3829 C (incl hs hz (by decide))
  · exact noB3917 C (excl hs hz)

theorem noB3919 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,191,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB3805 C (incl hs hz (by decide))
  · exact noB3918 C (excl hs hz)

theorem noB3920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,191,89,59,53,19,29,79] 129) : False := noB3919 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB3921 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB3781 C (incl hs hz (by decide))
  · exact noB3920 C (excl hs hz)

theorem noB3922 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB3756 C (incl hs hz (by decide))
  · exact noB3921 C (excl hs hz)

theorem noB3943 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] .L))) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB3974 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,229,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4005 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,229,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5,7] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4092 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.B 751 (.W 1025 [3,5,7,11] .L) (.W 1025 [3,5,7,11] .L))) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13,17] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13,17] .L)))))) (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,7,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))) (.B 457 (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13,23] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13,17,23] .L)))) (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,7,13,17,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB4093 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB4005 C (incl hs hz (by decide))
  · exact noB4092 C (excl hs hz)

theorem noB4094 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB3974 C (incl hs hz (by decide))
  · exact noB4093 C (excl hs hz)

theorem noB4095 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,59,53,19,29,79] 129) : False := noB4094 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB4127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,179,137,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB4158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7] .L)) (.W 513 [3,7,11] (.W 751 [3,5,7] .L)))) (.B 367 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5,7] .L))) (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,229,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7,11] (.W 859 [3,5,7] .L)) (.W 513 [3,7,11] (.W 859 [3,5,7] .L)))) (.B 367 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5,7] .L))) (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4257 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [283,191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,229,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.B 733 (.B 751 (.W 859 [3,5,7] .L) (.W 859 [3,5,7] .L)) (.B 751 (.W 859 [3,5,7] .L) (.W 859 [3,5,7] .L)))) (.W 513 [3,7,11] (.W 733 [3,5,7] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,7,11] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13,17] .L)))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7] .L)) (.W 513 [3,7,11] (.W 751 [3,5,7] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 859 [3,5,7] .L) (.W 751 [3,5,7,13,19] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 859 [3,5,7] .L) (.W 751 [3,5,7,13,17,19] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB4313 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [283,281,257,239,229,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5,7] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 709 [3,5,7] .L) (.W 709 [3,5,7,13,23] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 709 [3,5,7] .L) (.W 709 [3,5,7,13,17,23] .L)))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5,7] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5,7] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 709 [3,5,7] .L) (.W 709 [3,5,7,13,19,23] .L))) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,19,23] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB4314 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,229,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 283 ∈ P
  · exact noB4257 C (incl hs hz (by decide))
  · exact noB4313 C (excl hs hz)


theorem noB4315 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,229,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB4189 C (incl hs hz (by decide))
  · exact noB4314 C (excl hs hz)

theorem noB4316 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB4158 C (incl hs hz (by decide))
  · exact noB4315 C (excl hs hz)

theorem noB4317 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,179,137,89,59,53,19,29,79] 129) : False := noB4316 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB4318 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,179,137,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB4127 C (incl hs hz (by decide))
  · exact noB4317 C (excl hs hz)

theorem noB4319 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB4095 C (incl hs hz (by decide))
  · exact noB4318 C (excl hs hz)

theorem noB4412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,229,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 281 (.B 283 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L))) (.B 283 (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,11] .L) (.W 751 [3,5,11,13,17] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13] .L))) (.W 513 [3,5,7] (.W 563 [3,5,13,17] .L))))) (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] (.W 751 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L)))) (.B 457 (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,11,13,23] .L)) (.W 513 [3,5,7] (.W 563 [3,5,11,13,17,23] .L))) (.W 487 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4469 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,229,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L)))) (.B 457 (.B 487 (.W 513 [3,7] (.W 761 [3,5,7,11,13] .L)) (.W 513 [3,5,7] (.W 761 [3,5,11,13,17] .L))) (.B 487 (.W 513 [3,7] (.W 761 [3,5,7,13] .L)) (.W 513 [3,5,7] (.W 761 [3,5,13,17] .L))))) (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11] .L)) (.W 513 [3,7] (.W 1025 [3,5,11] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L)))) (.B 457 (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,11,13,23] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB4555 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,11] .L) (.W 751 [3,5,11,13,17] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 1025 [3,5,7] .L) (.W 751 [3,5,7,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5] .L) (.W 751 [3,5,13,17] .L))))) (.B 457 (.B 487 (.W 513 [3,7] (.B 563 (.W 761 [3,5,7,11,13] .L) (.W 751 [3,5,7,11,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 761 [3,5,11,13,17] .L) (.W 751 [3,5,11,13,17] .L)))) (.B 487 (.W 513 [3,7] (.B 563 (.W 761 [3,5,7,13] .L) (.W 751 [3,5,7,13] .L))) (.W 513 [3,5,7] (.W 563 [3,5,13,17] .L))))) (.B 383 (.B 457 (.B 487 (.W 513 [3,5,7] (.B 563 (.W 1025 [3,5,7,11] .L) (.W 751 [3,5,7,11,13,23] .L))) (.W 513 [3,5,7] (.W 563 [3,5,11,13,17,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 563 [3,5,13,17,23] .L)))) (.B 457 (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,11,13,23] .L)) (.W 513 [3,5,7] (.W 563 [3,5,11,13,17,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB4469 C (incl hs hz (by decide))
  · exact noB4555 C (excl hs hz)

theorem noB4557 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB4412 C (incl hs hz (by decide))
  · exact noB4556 C (excl hs hz)

theorem noB4558 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,89,59,53,19,29,79] 129) : False := noB4557 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB4584 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,239,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.W 487 [3,7] .L))) _ _ _ (by decide +kernel) hs

theorem noB4675 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 281 (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L)))) (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.W 487 [3,7] .L))) (.B 283 (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7] (.B 563 (.W 733 [3,5] .L) (.W 733 [3,5,13,17] .L))))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19] .L)) (.W 513 [3,5,7] (.W 563 [3,5,13,17,19] .L))))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 563 [3,5,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))) (.W 487 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4676 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB4584 C (incl hs hz (by decide))
  · exact noB4675 C (excl hs hz)

theorem noB4677 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,89,59,53,19,29,79] 129) : False := noB4676 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB4702 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,257,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7,11] (.W 919 [3,5,7] .L)) (.W 513 [3,7,11] (.W 919 [3,5] .L)))) (.B 367 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] .L)) (.W 487 [3,7,11] .L))) _ _ _ (by decide +kernel) hs

theorem noB4791 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,239,229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7,11] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 733 [3,5] .L) (.W 733 [3,5,7,13,17] .L)))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 751 [3,5,7] .L)) (.W 513 [3,7,11] (.W 751 [3,5] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,19] .L)) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,19] .L)))))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,23] .L))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5] .L))) (.B 479 (.W 487 [3,7] .L) (.W 487 [3,5,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB4792 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [257,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB4702 C (incl hs hz (by decide))
  · exact noB4791 C (excl hs hz)

theorem noB4866 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [281,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 283 (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] (.W 733 [3,5] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,13] .L)) (.W 513 [3,5,7,11] (.W 733 [3,5,7,13,17] .L))))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 859 [3,5,7] .L)) (.W 513 [3,7,11] (.W 859 [3,5] .L))) (.B 479 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.W 761 [3,5,7,13,19] .L)) (.W 513 [3,5,7,11] (.W 761 [3,5,7,13,17,19] .L)))))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] (.W 709 [3,5] .L))) (.B 479 (.W 487 [3,7] .L) (.B 487 (.W 513 [3,5,7,11] (.W 709 [3,5,7,13,23] .L)) (.W 513 [3,5,7,11] .L)))) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 709 [3,5,7] .L)) (.W 513 [3,7,11] .L)) (.W 479 [3,5,7,11] .L)))) _ _ _ (by decide +kernel) hs

theorem noB4953 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [283,127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 359 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,7,11] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7,11] (.B 563 (.W 733 [3,5] .L) (.W 733 [3,5,7,13,17] .L))))) (.B 479 (.B 487 (.W 513 [3,7] (.B 563 (.W 733 [3,5,7] .L) (.W 733 [3,5,7,13] .L))) (.W 513 [3,5,7] (.W 563 [3,5,13,17] .L))) (.B 487 (.W 513 [3,7,11] (.B 563 (.W 733 [3,5,7,13] .L) (.W 719 [3,5,7,13] .L))) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17] .L))))) (.B 383 (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] (.W 751 [3,5] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 859 [3,5,7] .L) (.W 751 [3,5,7,13,19] .L))) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,19] .L)))) (.B 479 (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,19] .L)) (.W 513 [3,5,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,19] .L)) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,19] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB5013 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [283,281,257,239,229,191,179,137,89,59,53,19,29,79] 257) : False := sound C (.B 359 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 479 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] (.W 733 [3,5] .L))) (.B 487 (.W 513 [3,5,7,11] (.B 563 (.W 709 [3,5,7] .L) (.W 709 [3,5,7,13,23] .L))) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,23] .L)))) (.B 479 (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,23] .L)) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,23] .L))))) (.B 383 (.B 479 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7] .L)) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7,11] (.W 563 [3,5,7,13,17,19,23] .L)))) (.B 479 (.W 487 [3,5,7] .L) (.W 487 [3,5,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB5014 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [281,257,239,229,191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 283 ∈ P
  · exact noB4953 C (incl hs hz (by decide))
  · exact noB5013 C (excl hs hz)

theorem noB5015 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [257,239,229,191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 281 ∈ P
  · exact noB4866 C (incl hs hz (by decide))
  · exact noB5014 C (excl hs hz)

theorem noB5016 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,179,137,89,59,53,19,29,79] 257) : False := by
  by_cases hz : 257 ∈ P
  · exact noB4792 C (incl hs hz (by decide))
  · exact noB5015 C (excl hs hz)

theorem noB5017 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,179,137,89,59,53,19,29,79] 129) : False := noB5016 C (extend (F := [3,11]) C hs (by decide +kernel))

theorem noB5018 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB4677 C (incl hs hz (by decide))
  · exact noB5017 C (excl hs hz)

theorem noB5019 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB4558 C (incl hs hz (by decide))
  · exact noB5018 C (excl hs hz)

theorem noB5020 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB4319 C (incl hs hz (by decide))
  · exact noB5019 C (excl hs hz)

theorem noB5021 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB3943 C (incl hs hz (by decide))
  · exact noB5020 C (excl hs hz)

theorem noB5022 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB3922 C (incl hs hz (by decide))
  · exact noB5021 C (excl hs hz)

theorem noB5023 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,19,29,79] 65) : False := noB5022 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB5061 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [127,89,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.B 283 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))) (.B 239 (.W 257 [3,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,11] (.B 257 (.B 283 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 281 (.B 283 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 283 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB5067 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) _ _ _ (by decide +kernel) hs

theorem noB5098 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,191,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,127,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 257 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 281 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 283 (.B 383 (.B 457 (.B 487 (.W 513 [3,7] (.W 751 [3,5,7,11] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)) (.W 457 [3,5,7] .L)) (.B 383 (.W 457 [3,7] .L) (.W 457 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB5166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,179,137,127,89,59,53,19,29,79] 129) : False := sound C (.B 239 (.W 257 [3,11] (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)))) (.W 257 [3,11] (.B 257 (.B 283 (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))) (.B 281 (.B 283 (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))) (.B 283 (.B 367 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] .L)) (.B 479 (.W 487 [3,7] .L) (.W 487 [3,5,7,11] .L))) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L))) (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB5167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,127,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB5098 C (incl hs hz (by decide))
  · exact noB5166 C (excl hs hz)

theorem noB5200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,127,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 257 (.B 281 (.B 283 (.W 457 [7] .L) (.W 457 [7] .L)) (.B 283 (.B 383 (.W 457 [3,7] .L) (.W 457 [3,5,7] .L)) (.W 383 [3,5,7] .L))) (.B 281 (.B 283 (.B 383 (.W 457 [7] .L) (.W 457 [5,7] .L)) (.W 383 [5,7] .L)) (.B 283 (.B 383 (.W 457 [3,5,7] .L) (.W 457 [3,5,7] .L)) (.W 383 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB5239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,127,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 257 (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.W 367 [3,7] .L)) (.B 281 (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.W 367 [3,7] .L)) (.B 283 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB5305 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,179,137,127,89,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 257 (.B 281 (.B 283 (.B 367 (.W 487 [7,11] .L) (.W 487 [3,7,11] .L)) (.W 367 [3,7,11] .L)) (.B 283 (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L))) (.W 367 [3,5,7,11] .L))) (.B 281 (.B 283 (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L))) (.W 367 [3,5,7,11] .L)) (.B 283 (.B 359 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)))) (.B 359 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)) (.W 383 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB5306 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,127,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB5239 C (incl hs hz (by decide))
  · exact noB5305 C (excl hs hz)

theorem noB5307 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,127,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB5200 C (incl hs hz (by decide))
  · exact noB5306 C (excl hs hz)

theorem noB5308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,127,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB5167 C (incl hs hz (by decide))
  · exact noB5307 C (excl hs hz)

theorem noB5309 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB5067 C (incl hs hz (by decide))
  · exact noB5308 C (excl hs hz)

theorem noB5310 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [127,89,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB5061 C (incl hs hz (by decide))
  · exact noB5309 C (excl hs hz)

theorem noB5311 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [127,89,59,53,19,29,79] 65) : False := noB5310 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB5312 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB5023 C (incl hs hz (by decide))
  · exact noB5311 C (excl hs hz)

theorem noB5313 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,23,11,5,7,17,67,83,331,661] [59,53,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB3725 C (incl hs hz (by decide))
  · exact noB5312 C (excl hs hz)

theorem noB5333 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,89,61,47,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.B 487 (.W 513 [3,5,7] (.W 547 [3,5,7] .L)) (.W 513 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 487 [3,5,7] .L) (.B 281 (.W 487 [3,5,7] .L) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB5421 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,89,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,71,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.B 257 (.B 367 (.B 487 (.W 513 [3,5,7] (.W 733 [3,5,7] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)) (.B 281 (.B 367 (.B 487 (.W 513 [3,5,7] (.W 733 [3,5,7] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,5,7] (.W 733 [3,5,7] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7] .L))) (.B 487 (.W 513 [3,5,7] (.W 563 [3,5,7,13] .L)) (.W 513 [3,5,7] .L))) (.B 383 (.B 487 (.W 513 [3,5,7] (.W 751 [3,5,7] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)))))) (.W 257 [3,11] (.B 257 (.B 281 (.B 367 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))) (.B 281 (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB5422 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,89,61,47,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB5333 C (incl hs hz (by decide))
  · exact noB5421 C (excl hs hz)

theorem noB5423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,89,61,47,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,19,29,79] 65) : False := noB5422 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB5460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,47,43,31,23,11,5,7,17,67,83,331,661] [127,71,59,53,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,11] (.W 487 [3,5,7] .L)) (.W 257 [3,11] (.B 257 (.W 487 [3,5,7] .L) (.B 281 (.W 487 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.W 257 [3,11] (.B 257 (.W 367 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,11] (.B 257 (.B 281 (.W 367 [5,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [5,7] .L) (.W 367 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB5461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,47,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB5423 C (incl hs hz (by decide))
  · exact noB5460 C (excl hs hz)

theorem noB5558 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,47,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.W 257 [3,11] (.W 487 [3,7,11] .L)) (.B 191 (.B 229 (.W 257 [3,11] (.W 457 [3,7] .L)) (.W 257 [3,11] (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)))) (.B 229 (.W 257 [3,11] (.B 257 (.W 457 [3,7] .L) (.B 281 (.W 457 [3,7] .L) (.B 383 (.W 457 [3,7] .L) (.W 457 [3,5,7] .L))))) (.B 239 (.W 257 [3,11] (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,11] (.B 257 (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 281 (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L))))))))))) (.W 129 [3,5,7,11] (.B 137 (.W 257 [3,11] (.W 487 [3,7,11] .L)) (.B 191 (.B 229 (.W 257 [3,11] (.W 457 [3,7] .L)) (.W 257 [3,11] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,11] (.B 257 (.W 457 [3,7] .L) (.B 281 (.W 457 [7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L)))))))))) _ _ _ (by decide +kernel) hs

theorem noB5574 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,137,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.W 487 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB5630 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,137,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,107,89,71,59,53,19,29,79] 129) : False := sound C (.B 239 (.W 257 [3,11] (.B 257 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.B 383 (.B 487 (.W 513 [3,7] (.W 547 [3,5,7] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L))))) (.W 257 [3,11] (.B 257 (.B 281 (.W 487 [3,7,11] .L) (.B 383 (.B 487 (.W 513 [3,7,11] (.W 547 [3,5,7] .L)) (.W 513 [3,7,11] .L)) (.W 479 [3,5,7,11] .L))) (.B 281 (.B 383 (.B 487 (.W 513 [3,7,11] (.W 547 [3,5,7] .L)) (.W 513 [3,7,11] .L)) (.W 479 [3,5,7,11] .L)) (.B 359 (.W 487 [3,7] .L) (.B 383 (.B 479 (.W 487 [3,7] .L) (.B 487 (.W 513 [3,7,11] (.W 547 [3,5,7,13] .L)) (.W 513 [3,5,7,11] .L))) (.W 479 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB5688 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,107,89,71,59,53,19,29,79] 129) : False := sound C (.B 239 (.W 257 [3,11] (.B 257 (.B 281 (.W 487 [3,7] .L) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 281 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))) (.W 257 [3,5,11] (.B 257 (.B 281 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 359 (.W 487 [3,7] .L) (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)))) (.B 269 (.W 487 [3,7] .L) (.B 281 (.B 359 (.W 487 [3,7] .L) (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L))) (.B 359 (.W 383 [3,5,7] .L) (.B 383 (.W 479 [3,5,7,11] .L) (.W 431 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB5689 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB5630 C (incl hs hz (by decide))
  · exact noB5688 C (excl hs hz)

theorem noB5690 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB5574 C (incl hs hz (by decide))
  · exact noB5689 C (excl hs hz)

theorem noB5733 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,71,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.B 257 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 281 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))))) (.W 257 [3,11] (.B 257 (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs


theorem noB5772 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,191,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,107,89,71,59,53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 281 (.B 383 (.W 457 [3,7] .L) (.W 457 [3,5,7] .L)) (.B 383 (.B 457 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.W 457 [3,5,7] .L))) (.B 281 (.B 383 (.B 457 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.W 457 [3,5,7] .L)) (.B 383 (.B 457 (.B 487 (.W 513 [3,7] .L) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)) (.B 431 (.W 457 [3,7] .L) (.W 457 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB5825 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,191,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,179,137,107,89,71,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11] (.B 257 (.B 281 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))) (.B 281 (.B 367 (.B 383 (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 563 [3,5,7,13] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB5922 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,179,137,107,89,71,59,53,19,29,79] 257) : False := sound C (.B 257 (.B 281 (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L))) (.B 359 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 479 (.W 487 [3,7] .L) (.B 487 (.W 513 [3,7,11] (.W 563 [3,5,7,13] .L)) (.W 513 [3,5,7,11] .L))) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L))))) (.B 269 (.W 367 [3,7] .L) (.B 281 (.B 359 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 479 (.W 487 [3,7] .L) (.W 487 [3,5,7,11] .L)) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)))) (.B 359 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.B 479 (.W 487 [3,5,7] .L) (.B 487 (.W 513 [3,7,11] (.W 563 [3,5,7,13] .L)) (.W 513 [3,5,7,11] .L))) (.B 431 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L))) (.B 383 (.W 479 [3,5,7,11] .L) (.B 431 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB5923 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,179,137,107,89,71,59,53,19,29,79] 129) : False := noB5922 C (extend (F := [3,5,11]) C hs (by decide +kernel))

theorem noB5924 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,179,137,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB5825 C (incl hs hz (by decide))
  · exact noB5923 C (excl hs hz)

theorem noB5925 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB5772 C (incl hs hz (by decide))
  · exact noB5924 C (excl hs hz)

theorem noB5946 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [229,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,107,89,71,59,53,19,29,79] 129) : False := sound C (.W 257 [3,5,7,11] (.B 257 (.B 281 (.W 383 [3,5,7] .L) (.B 383 (.W 457 [3,5,7] .L) (.W 431 [3,5,7] .L))) (.B 281 (.B 383 (.W 457 [3,5,7] .L) (.W 431 [3,5,7] .L)) (.B 383 (.W 431 [3,5,7] .L) (.W 431 [3,5,7,17] .L))))) _ _ _ (by decide +kernel) hs

theorem noB5991 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [239,127,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,107,89,71,59,53,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 281 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L)) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))) (.B 281 (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 431 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 431 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB6063 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [239,229,191,179,137,107,89,71,59,53,19,29,79] 129) : False := sound C (.W 257 [3,5,7,11] (.B 257 (.B 269 (.W 367 [3,7] .L) (.B 281 (.B 359 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)))) (.B 359 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 479 [3,5,7,11] .L) (.W 431 [3,5,7,11] .L)) (.B 383 (.W 479 [3,5,7,11] .L) (.W 431 [3,5,7,11] .L)))))) (.B 269 (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.B 359 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 479 [3,5,7,11] .L) (.W 431 [3,5,7,11] .L)) (.B 383 (.W 479 [3,5,7,11] .L) (.W 431 [3,5,7,11] .L)))) (.B 359 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.B 431 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.W 431 [3,5,7,11,17] .L)) (.B 383 (.W 431 [3,5,7,11] .L) (.W 431 [3,5,7,11,17] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB6064 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [229,191,179,137,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 239 ∈ P
  · exact noB5991 C (incl hs hz (by decide))
  · exact noB6063 C (excl hs hz)

theorem noB6065 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 229 ∈ P
  · exact noB5946 C (incl hs hz (by decide))
  · exact noB6064 C (excl hs hz)

theorem noB6066 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB5925 C (incl hs hz (by decide))
  · exact noB6065 C (excl hs hz)

theorem noB6067 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB5733 C (incl hs hz (by decide))
  · exact noB6066 C (excl hs hz)

theorem noB6068 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB5690 C (incl hs hz (by decide))
  · exact noB6067 C (excl hs hz)

theorem noB6069 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,19,29,79] 65) : False := noB6068 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB6136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,61,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,89,71,59,53,19,29,79] 129) : False := sound C (.B 179 (.B 191 (.W 257 [3,11] (.W 487 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.B 239 (.W 257 [3,11] (.B 257 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L)))) (.W 257 [3,11] (.B 257 (.B 281 (.W 487 [3,7,11] .L) (.W 383 [3,5,7,11] .L)) (.B 281 (.W 383 [3,5,7,11] .L) (.B 359 (.W 487 [3,7] .L) (.W 383 [3,5,7,11] .L)))))) (.B 239 (.W 257 [3,11] (.B 257 (.B 281 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L)) (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 257 (.B 281 (.W 383 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB6155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,61,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,107,89,71,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.B 257 (.W 367 [3,7] .L) (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,11] (.B 257 (.W 281 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB6239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,127,107,89,71,59,53,19,29,79] 129) : False := sound C (.B 191 (.B 229 (.W 257 [3,5,11] (.B 257 (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)) (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,11] (.B 257 (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 257 (.B 281 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)) (.B 269 (.W 367 [3,7] .L) (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))) (.B 229 (.W 257 [3,5,7,11] (.B 257 (.B 281 (.W 383 [5,7] .L) (.W 383 [3,5,7] .L)) (.B 281 (.W 383 [5,7] .L) (.W 383 [3,5,7,17] .L)))) (.B 239 (.W 257 [3,5,11] (.B 257 (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,7,11] (.B 257 (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11,17] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB6240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB6155 C (incl hs hz (by decide))
  · exact noB6239 C (excl hs hz)

theorem noB6241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,89,71,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB6136 C (incl hs hz (by decide))
  · exact noB6240 C (excl hs hz)

theorem noB6242 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [127,107,89,71,59,53,19,29,79] 65) : False := noB6241 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB6243 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB6069 C (incl hs hz (by decide))
  · exact noB6242 C (excl hs hz)

theorem noB6244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB5558 C (incl hs hz (by decide))
  · exact noB6243 C (excl hs hz)

theorem noB6245 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB5461 C (incl hs hz (by decide))
  · exact noB6244 C (excl hs hz)

theorem noB6246 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [59,53,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB5313 C (incl hs hz (by decide))
  · exact noB6245 C (excl hs hz)

theorem noB6247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,23,11,5,7,17,67,83,331,661] [59,53,19,29,79] 33) : False := noB6246 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB6262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.W 257 [3,11,13] (.B 283 (.B 367 (.W 513 [3,5,7] .L) (.W 513 [3,5,7] .L)) (.W 367 [3,5,7] .L)))) (.W 129 [3,5,7] (.W 257 [3,11,13] (.W 283 [3,5,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB6297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,47,43,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11,13] (.B 283 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L))) (.B 239 (.W 257 [3,11,13] (.B 283 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.B 281 (.B 283 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.B 283 (.B 383 (.W 513 [3,7,11] .L) (.W 479 [3,7,11] .L)) (.W 383 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB6303 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,71,47,43,31,23,11,5,7,17,67,83,331,661] [137,89,61,59,53,19,29,79] 129) : False := sound C (.W 257 [3,11,13] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) _ _ _ (by decide +kernel) hs

theorem noB6389 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,61,59,53,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 281 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 283 (.B 383 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 383 (.W 457 [3,7] .L) (.W 457 [3,5,7] .L)))))) (.B 239 (.W 257 [3,11,13] (.B 283 (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 367 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.B 367 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.B 367 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L))) (.B 281 (.B 283 (.B 367 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.B 367 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L))) (.B 283 (.B 367 (.B 383 (.W 513 [3,7,11] .L) (.W 479 [3,7,11] .L)) (.B 383 (.W 513 [3,7,11] .L) (.W 479 [3,5,7,11] .L))) (.B 367 (.B 383 (.W 513 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.B 383 (.W 513 [3,7,11] .L) (.W 479 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB6478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,47,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,89,61,59,53,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 283 (.W 383 [3,7] .L) (.W 383 [3,5,7] .L))) (.B 281 (.B 283 (.W 383 [3,7] .L) (.W 383 [3,5,7] .L)) (.B 283 (.W 383 [3,7] .L) (.W 383 [3,5,7] .L))))) (.B 239 (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 281 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 283 (.B 367 (.B 383 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.W 383 [3,5,7] .L)) (.W 367 [3,5,7] .L))))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)) (.B 283 (.B 367 (.B 383 (.W 513 [3,7,11] .L) (.W 479 [3,7,11] .L)) (.W 383 [3,5,7,11] .L)) (.W 367 [3,5,7,11] .L))) (.B 281 (.B 283 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L)) (.B 283 (.B 359 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 479 [3,7,11] .L) (.W 479 [3,7,11] .L)) (.W 383 [3,5,7,11] .L))) (.W 359 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB6479 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,61,59,53,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB6389 C (incl hs hz (by decide))
  · exact noB6478 C (excl hs hz)

theorem noB6480 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,47,43,31,23,11,5,7,17,67,83,331,661] [137,89,61,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB6303 C (incl hs hz (by decide))
  · exact noB6479 C (excl hs hz)

theorem noB6481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,47,43,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB6297 C (incl hs hz (by decide))
  · exact noB6480 C (excl hs hz)

theorem noB6482 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,47,43,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,19,29,79] 65) : False := noB6481 C (extend (F := [3,5,7]) C hs (by decide +kernel))

theorem noB6505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,71,47,43,31,23,11,5,7,17,67,83,331,661] [127,89,61,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11,13] (.B 283 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L))) (.B 239 (.W 257 [3,11,13] (.W 283 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 283 [3,7,11] .L) (.B 281 (.W 283 [3,7,11] .L) (.B 283 (.W 383 [3,7,11] .L) (.W 383 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB6579 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,43,31,23,11,5,7,17,67,83,331,661] [137,127,89,61,59,53,19,29,79] 129) : False := sound C (.B 179 (.W 257 [3,11,13] .L) (.B 191 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 281 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 283 (.W 383 [3,7] .L) (.W 383 [3,5,7] .L))))) (.B 239 (.W 257 [3,11,13] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)) (.B 281 (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)) (.B 283 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L))))))) (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 281 [3,5,7] .L) (.W 281 [3,5,7] .L))) (.B 239 (.W 257 [3,5,11,13] (.B 257 (.W 283 [3,7] .L) (.W 281 [3,5,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 281 [3,5,7,11] .L) (.B 281 (.W 283 [3,5,7,11] .L) (.B 283 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB6580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,43,31,23,11,5,7,17,67,83,331,661] [127,89,61,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB6505 C (incl hs hz (by decide))
  · exact noB6579 C (excl hs hz)

theorem noB6581 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,43,31,23,11,5,7,17,67,83,331,661] [127,89,61,59,53,19,29,79] 65) : False := noB6580 C (extend (F := [3,5,7]) C hs (by decide +kernel))

theorem noB6582 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,43,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB6482 C (incl hs hz (by decide))
  · exact noB6581 C (excl hs hz)

theorem noB6583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,43,31,23,11,5,7,17,67,83,331,661] [61,59,53,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB6262 C (incl hs hz (by decide))
  · exact noB6582 C (excl hs hz)

theorem noB6637 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,47,43,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,11,13] (.W 513 [3,5,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 513 [3,5,7] .L) (.B 281 (.W 513 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))))) (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,11,13] (.W 513 [3,5,7] .L)) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] (.B 257 .L (.W 281 [3,5,7] .L))) (.W 257 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB6693 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,47,43,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,11,13] (.W 513 [3,7,11] .L)) (.B 191 (.B 229 (.W 257 [3,11,13] (.W 457 [3,7] .L)) (.W 257 [3,11,13] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 457 [3,7] .L) (.B 281 (.W 457 [3,7] .L) (.W 383 [3,7] .L)))) (.B 239 (.W 257 [3,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L))))))))) (.W 129 [3,5,7] (.B 137 (.W 257 [3,11,13] .L) (.B 191 (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB6757 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,19,29,79] 129) : False := sound C (.B 179 (.B 191 (.W 257 [3,11,13] (.W 513 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 513 [3,7] .L) (.B 281 (.W 513 [3,7] .L) (.W 383 [3,7] .L))))) (.B 191 (.B 239 (.W 257 [3,5,11,13] (.B 257 (.W 513 [3,7] .L) (.B 281 (.W 513 [3,7] .L) (.W 383 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 513 [3,7,11] .L) (.W 383 [3,7,11] .L)) (.B 281 (.W 383 [3,7,11] .L) (.W 359 [3,7,11] .L))))) (.B 239 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 513 [3,7] .L) (.W 383 [3,7] .L)) (.B 281 (.W 383 [3,7] .L) (.W 383 [3,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 383 [3,7,11] .L) (.W 359 [3,7,11] .L)) (.B 269 .L (.B 281 (.W 359 [3,7,11] .L) (.W 359 [3,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB6776 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,71,61,59,53,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7] .L) (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.W 281 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB6860 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,47,43,31,23,11,5,7,17,67,83,331,661] [179,137,107,89,71,61,59,53,19,29,79] 129) : False := sound C (.B 191 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 383 [3,7] .L) (.W 383 [3,7] .L)) (.B 281 (.W 383 [3,7] .L) (.W 383 [3,7] .L)))) (.B 239 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)) (.B 269 (.W 367 [3,7] .L) (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))) (.B 229 (.W 257 [3,5,7,11,13] (.B 257 (.B 281 (.W 383 [3,7] .L) (.W 383 [3,7] .L)) (.B 281 (.W 383 [3,7] .L) (.W 383 [3,7,17] .L)))) (.B 239 (.W 257 [3,5,11,13] (.B 257 (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,7,11,13] (.B 257 (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11,17] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB6861 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,47,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,71,61,59,53,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB6776 C (incl hs hz (by decide))
  · exact noB6860 C (excl hs hz)

theorem noB6862 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB6757 C (incl hs hz (by decide))
  · exact noB6861 C (excl hs hz)

theorem noB6863 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,19,29,79] 65) : False := noB6862 C (extend (F := [3,5,7]) C hs (by decide +kernel))

theorem noB6937 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [127,107,89,71,61,59,53,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.B 179 (.B 191 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 239 (.W 257 [3,5,11,13] (.B 257 .L (.W 281 [3,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 281 [3,7,11] .L) (.B 281 (.W 383 [3,7,11] .L) (.W 359 [3,7,11] .L))))) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 257 .L (.W 269 [3,7,11] .L)))))) (.B 179 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 281 [3,7] .L) (.W 281 [3,7] .L))) (.B 239 (.W 257 [3,5,11,13] (.B 257 .L (.W 281 [3,5,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 281 [3,5,7,11] .L) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))) (.B 229 (.W 257 [3,5,7,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] (.B 257 .L (.W 269 [3,5,7,11,17] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB6938 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB6863 C (incl hs hz (by decide))
  · exact noB6937 C (excl hs hz)

theorem noB6939 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB6693 C (incl hs hz (by decide))
  · exact noB6938 C (excl hs hz)

theorem noB6940 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB6637 C (incl hs hz (by decide))
  · exact noB6939 C (excl hs hz)

theorem noB6941 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [61,59,53,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB6583 C (incl hs hz (by decide))
  · exact noB6940 C (excl hs hz)

theorem noB6942 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [61,59,53,19,29,79] 33) : False := noB6941 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB6943 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [59,53,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB6247 C (incl hs hz (by decide))
  · exact noB6942 C (excl hs hz)

theorem noB6944 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [53,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB3678 C (incl hs hz (by decide))
  · exact noB6943 C (excl hs hz)

theorem noB6945 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB1368 C (incl hs hz (by decide))
  · exact noB6944 C (excl hs hz)

theorem noB6963 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 129) : False := sound C (.B 211 (.W 257 [3,5,11] (.B 421 (.B 487 (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7,23,29] .L) (.W 1025 [3,5,7,23,29] .L))) (.W 513 [3,7] (.W 547 [3,5,23,29] .L))) (.W 487 [3,7] .L))) (.W 257 [3,5,11] (.W 487 [3,7] .L))) _ _ _ (by decide +kernel) hs

theorem noB7006 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [137,47,19,29,79] 129) : False := sound C (.B 211 (.W 257 [3,5,11] (.B 367 (.B 421 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23,29] .L)) (.W 513 [3,7] (.W 733 [3,5,7,23,29] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,7,23] .L)))) (.B 421 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23,29] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,23,29] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)))))) (.W 257 [3,5,11] (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)))) _ _ _ (by decide +kernel) hs


theorem noB7082 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [211,127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [191,137,47,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 367 (.B 421 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23,29] .L)) (.W 513 [3,7] (.W 733 [3,5,23,29] .L))) (.W 487 [3,7] .L)) (.B 421 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 353 (.B 367 (.B 421 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,29] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)) (.B 421 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 367 (.B 383 (.B 421 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23,29] .L)) (.W 513 [3,7] (.W 733 [3,5,23,29] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,23] .L)))) (.B 421 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23,29] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7,13,17,23,29] .L))) (.W 487 [3,5,7] .L))) (.B 383 (.B 421 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23,29] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)) (.B 421 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [211,191,137,47,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 317 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [191,137,47,19,29,79] 129) : False := by
  by_cases hz : 211 ∈ P
  · exact noB7082 C (incl hs hz (by decide))
  · exact noB7112 C (excl hs hz)

theorem noB7114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [137,47,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB7006 C (incl hs hz (by decide))
  · exact noB7113 C (excl hs hz)

theorem noB7115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB6963 C (incl hs hz (by decide))
  · exact noB7114 C (excl hs hz)

theorem noB7116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 65) : False := noB7115 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB7149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,53,43,31,23,11,5,7,17,67,83,331,661] [127,47,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 137 (.B 211 (.W 257 [3,5] (.W 421 [3,7] .L)) (.W 257 [3,5] (.W 487 [3,7] .L))) (.B 191 (.B 211 (.W 257 [3,5] (.B 367 (.W 421 [3,7] .L) (.W 421 [3,7] .L))) (.W 257 [3,5] (.W 367 [3,7] .L))) (.B 211 (.W 257 [3,5] (.B 257 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5] (.B 257 (.W 367 [3,7] .L) (.W 317 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB7116 C (incl hs hz (by decide))
  · exact noB7149 C (excl hs hz)

theorem noB7151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 33) : False := noB7150 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB7202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,43,31,23,11,5,7,17,67,83,331,661] [61,47,19,29,79] 33) : False := sound C (.W 65 [3] (.B 127 (.W 129 [3,5,7] (.B 137 (.B 211 (.W 257 [3,5,11,13] (.W 421 [3,7] .L)) (.W 257 [3,5,11,13] (.W 513 [3,7] .L))) (.B 191 (.B 211 (.W 257 [3,5,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.W 367 [3,7] .L))) (.B 211 (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7] .L) (.W 317 [3,5,7] .L))))))) (.W 129 [3,5,7] (.B 137 (.B 211 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L)) (.B 191 (.B 211 (.W 257 [3,5,13] (.W 367 [3,7] .L)) (.W 257 [3,5,13] .L)) (.B 211 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB7151 C (incl hs hz (by decide))
  · exact noB7202 C (excl hs hz)

theorem noB7276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,53,43,31,23,11,5,7,17,67,83,331,661] [59,47,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 211 (.B 229 (.W 257 [3,11] (.B 283 (.B 421 (.B 457 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,11,29] .L)) (.W 513 [3,7] (.W 1025 [3,5,11,29] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,29] .L)) (.W 513 [3,7] .L))) (.W 457 [3,7] .L)) (.W 421 [3,7] .L))) (.W 257 [3,11] (.B 283 (.B 367 (.B 421 (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7,29] .L)) (.W 513 [3,7,11] (.W 733 [3,5,29] .L))) (.B 487 (.W 513 [3,7,11] (.W 733 [3,5,7] .L)) (.W 513 [3,7,11] .L))) (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))) (.B 367 (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.W 421 [3,7,11] .L))))) (.B 229 (.W 257 [3,11] (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L))) (.W 257 [3,11] (.B 283 (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7301 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,53,43,31,23,11,5,7,17,67,83,331,661] [127,59,47,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 211 (.B 229 (.W 257 [3] (.B 283 (.W 421 [7] .L) (.W 421 [7] .L))) (.W 257 [3] (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)))) (.B 229 (.W 257 [3] (.W 283 [3,7] .L)) (.W 257 [3] (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB7302 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,53,43,31,23,11,5,7,17,67,83,331,661] [59,47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB7276 C (incl hs hz (by decide))
  · exact noB7301 C (excl hs hz)

theorem noB7318 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,53,43,31,23,11,5,7,17,67,83,331,661] [71,59,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 211 (.W 257 [3,11] (.W 367 [3,5,7] .L)) (.W 257 [3,11] (.W 367 [3,5,7] .L)))) (.W 129 [3,5,7,11] (.B 211 (.W 257 [3] (.W 367 [5,7] .L)) (.W 257 [3] .L)))) _ _ _ (by decide +kernel) hs

theorem noB7350 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,53,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,47,19,29,79] 129) : False := sound C (.B 191 (.B 211 (.W 257 [3,11] (.W 421 [3,7,11] .L)) (.W 257 [3,11] (.W 487 [3,7,11] .L))) (.B 211 (.B 239 (.W 257 [3,11] (.W 421 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 421 [3,7,11] .L) (.W 383 [3,5,7,11] .L)))) (.B 239 (.W 257 [3,11] (.W 487 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 487 [3,7,11] .L) (.B 317 (.W 487 [3,7,11] .L) (.W 383 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7357 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,61,53,43,31,23,11,5,7,17,67,83,331,661] [137,89,71,59,47,19,29,79] 129) : False := sound C (.B 211 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.W 367 [3,7] .L))) _ _ _ (by decide +kernel) hs

theorem noB7416 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,61,53,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,71,59,47,19,29,79] 129) : False := sound C (.B 211 (.B 229 (.W 257 [3,11] (.B 257 (.W 421 [3,7] .L) (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.B 367 (.W 421 [3,7] .L) (.W 421 [3,7] .L))) (.W 257 [3,11] (.B 257 (.B 367 (.W 421 [3,7,11] .L) (.W 421 [3,7,11] .L)) (.B 367 (.B 383 (.B 421 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.W 421 [3,5,7,11] .L)) (.B 383 (.W 421 [3,7,11] .L) (.W 421 [3,5,7,11] .L))))))) (.B 229 (.W 257 [3,11] (.B 257 (.W 457 [3,7] .L) (.B 317 (.W 457 [3,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 367 [3,7,11] .L) (.B 317 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,89,71,59,47,19,29,79] 129) : False := sound C (.B 211 (.B 229 (.W 257 [3,11] (.B 257 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.B 257 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,11] (.B 257 (.W 317 [3,5,7] .L) (.W 317 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.B 257 (.W 367 [3,7] .L) (.W 317 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 317 [3,5,7,11] .L) (.B 317 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,43,31,23,11,5,7,17,67,83,331,661] [179,137,89,71,59,47,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB7416 C (incl hs hz (by decide))
  · exact noB7460 C (excl hs hz)

theorem noB7462 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,43,31,23,11,5,7,17,67,83,331,661] [137,89,71,59,47,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB7357 C (incl hs hz (by decide))
  · exact noB7461 C (excl hs hz)

theorem noB7463 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,47,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB7350 C (incl hs hz (by decide))
  · exact noB7462 C (excl hs hz)

theorem noB7464 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,47,19,29,79] 65) : False := noB7463 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB7491 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,61,53,43,31,23,11,5,7,17,67,83,331,661] [127,89,71,59,47,19,29,79] 129) : False := sound C (.B 191 (.B 211 (.W 257 [3] (.W 421 [3,7,11] .L)) (.W 257 [3] (.W 487 [3,7,11] .L))) (.B 211 (.B 239 (.W 257 [3] (.W 421 [3,7] .L)) (.W 257 [3] (.B 257 (.W 421 [3,7,11] .L) (.W 383 [3,5,7,11] .L)))) (.B 239 (.W 257 [3] .L) (.W 257 [3] (.B 257 .L (.W 317 [3,5,7,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB7562 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [137,127,89,71,59,47,19,29,79] 129) : False := sound C (.B 179 (.B 211 (.W 257 [3] .L) (.W 257 [3] .L)) (.B 191 (.B 211 (.B 229 (.W 257 [3] (.B 257 (.W 421 [3,7] .L) (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3] (.W 367 [3,7] .L)) (.W 257 [3] (.B 257 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L))))) (.B 229 (.W 257 [3] (.B 257 .L (.W 317 [3,5,7] .L))) (.B 239 (.W 257 [3] (.W 367 [3,7] .L)) (.W 257 [3] (.B 257 (.W 367 [3,7,11] .L) (.W 317 [3,5,7,11] .L)))))) (.B 211 (.B 229 (.W 257 [3,11] (.B 257 .L (.W 383 [5,7] .L))) (.B 239 (.W 257 [3] (.B 257 .L (.W 367 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3] .L) (.W 257 [3,11] (.B 257 .L (.W 317 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB7563 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [127,89,71,59,47,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB7491 C (incl hs hz (by decide))
  · exact noB7562 C (excl hs hz)

theorem noB7564 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [127,89,71,59,47,19,29,79] 65) : False := noB7563 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB7565 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB7464 C (incl hs hz (by decide))
  · exact noB7564 C (excl hs hz)

theorem noB7566 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [71,59,47,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB7318 C (incl hs hz (by decide))
  · exact noB7565 C (excl hs hz)

theorem noB7567 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [59,47,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB7302 C (incl hs hz (by decide))
  · exact noB7566 C (excl hs hz)

theorem noB7568 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,43,31,23,11,5,7,17,67,83,331,661] [59,47,19,29,79] 33) : False := noB7567 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB7600 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,53,43,31,23,11,5,7,17,67,83,331,661] [61,59,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 211 (.B 229 (.W 257 [3,11,13] (.B 283 (.W 421 [3,7] .L) (.W 421 [3,7] .L))) (.W 257 [3,11,13] (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)))) (.B 229 (.W 257 [3,11,13] (.W 283 [3,7] .L)) (.W 257 [3,11,13] (.W 283 [3,7,11] .L))))) (.W 129 [3,5,7] (.B 211 (.B 229 (.W 257 [3,13] .L) (.W 257 [3,13] .L)) (.W 229 [3,13] .L)))) _ _ _ (by decide +kernel) hs

theorem noB7611 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,53,43,31,23,11,5,7,17,67,83,331,661] [71,61,59,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 211 (.W 257 [3,11,13] (.W 367 [3,5,7] .L)) (.W 257 [3,11,13] .L))) (.W 129 [3,5,7] (.W 211 [3,13] .L))) _ _ _ (by decide +kernel) hs

theorem noB7705 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,53,43,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,47,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.B 191 (.B 211 (.W 257 [3,11,13] (.W 421 [3,7,11] .L)) (.W 257 [3,11,13] (.W 513 [3,7,11] .L))) (.B 211 (.B 239 (.W 257 [3,11,13] (.W 421 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 421 [3,7,11] .L) (.W 383 [3,7,11] .L)))) (.B 239 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L)))) (.B 179 (.B 211 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 421 [3,7] .L) (.W 383 [3,7] .L))) (.B 239 (.W 257 [3,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11,13] (.B 257 .L (.W 317 [3,7] .L))) (.B 239 (.W 257 [3,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,7,11] .L) (.W 317 [3,5,7,11] .L)))))) (.B 211 (.B 229 (.W 257 [3,5,11,13] (.B 257 .L (.W 383 [3,7] .L))) (.B 239 (.W 257 [3,5,11,13] (.B 257 .L (.W 367 [3,5,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB7729 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [127,89,71,61,59,47,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 137 (.B 191 (.B 211 (.W 257 [3,13] .L) (.W 257 [3,13] .L)) (.W 211 [3,5,13] .L)) (.B 179 (.W 211 [3,13] .L) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,13] .L) (.W 239 [3,5,13] .L)) (.W 229 [3,5,13] .L)) (.W 211 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB7730 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB7705 C (incl hs hz (by decide))
  · exact noB7729 C (excl hs hz)

theorem noB7731 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [71,61,59,47,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB7611 C (incl hs hz (by decide))
  · exact noB7730 C (excl hs hz)

theorem noB7732 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [61,59,47,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB7600 C (incl hs hz (by decide))
  · exact noB7731 C (excl hs hz)

theorem noB7733 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [61,59,47,19,29,79] 33) : False := noB7732 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB7734 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [59,47,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB7568 C (incl hs hz (by decide))
  · exact noB7733 C (excl hs hz)

theorem noB7735 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB7203 C (incl hs hz (by decide))
  · exact noB7734 C (excl hs hz)

theorem noB7778 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11] (.B 283 (.B 487 (.W 513 [3,7] (.B 547 (.W 1025 [3,5,7,23] .L) (.W 1025 [3,5,7,23] .L))) (.W 513 [3,7] (.W 547 [3,5,7,23] .L))) (.W 487 [3,7] .L))) (.W 257 [3,5,11] (.B 257 (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 283 (.B 353 (.W 487 [3,7] .L) (.B 383 (.B 487 (.W 513 [3,7] (.W 547 [3,5,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L))) (.B 353 (.W 487 [3,7] .L) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7862 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,59,43,31,23,11,5,7,17,67,83,331,661] [137,53,47,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] .L))) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 283 (.B 353 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7] .L)) (.W 513 [3,7] .L)) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] (.W 733 [3,5,7,23] .L))) (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23] .L)) (.W 513 [3,5,7] (.W 733 [3,5,7,13,17,23] .L)))) (.B 383 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7,23] .L)) (.W 513 [3,7] (.W 1025 [3,5,7,23] .L))) (.B 487 (.W 513 [3,5,7] (.W 761 [3,5,7,13,19,23] .L)) (.W 513 [3,5,7] .L))))) (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7954 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,43,31,23,11,5,7,17,67,83,331,661] [191,137,53,47,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 257 (.B 283 (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))) (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))))) (.B 283 (.B 353 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,13,23] .L)) (.W 513 [3,5,7] .L)) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))) (.B 353 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB7955 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,43,31,23,11,5,7,17,67,83,331,661] [137,53,47,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB7862 C (incl hs hz (by decide))
  · exact noB7954 C (excl hs hz)

theorem noB7956 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB7778 C (incl hs hz (by decide))
  · exact noB7955 C (excl hs hz)

theorem noB7957 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 65) : False := noB7956 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB8012 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,43,31,23,11,5,7,17,67,83,331,661] [127,53,47,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,5] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,5] (.B 257 (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))) (.B 191 (.W 257 [3,5] (.B 257 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 283 (.B 353 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L))) (.W 353 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 257 (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8013 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB7957 C (incl hs hz (by decide))
  · exact noB8012 C (excl hs hz)

theorem noB8045 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,59,43,31,23,11,5,7,17,67,83,331,661] [71,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.W 257 [3,5,11] (.W 487 [3,7] .L)) (.B 191 (.W 257 [3,5,11] (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,5,11] (.B 257 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L)))))) (.W 129 [3,5,7,11] (.B 137 (.W 257 [3,5] .L) (.B 191 (.W 257 [3,5] (.W 367 [3,7] .L)) (.W 257 [3,5] (.B 257 .L (.W 353 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,43,31,23,11,5,7,17,67,83,331,661] [107,71,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,5,11] (.B 257 (.B 353 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L)) (.B 353 (.W 383 [3,5,7] .L) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))) (.W 257 [3,5,11] (.B 257 (.W 353 [3,5,7] .L) (.B 353 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.W 257 [3,5,11] (.B 257 (.B 353 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L))) (.B 353 (.W 367 [3,5,7] .L) (.B 367 (.B 383 (.W 487 [3,5,7] .L) (.W 431 [3,5,7] .L)) (.W 383 [3,5,7] .L))))) (.W 257 [3,5,7,11] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7,17] .L)))))) (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,5,11] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,11] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)))) (.B 191 (.W 257 [3,5,11] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,7,11] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7,17] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,43,31,23,11,5,7,17,67,83,331,661] [71,53,47,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB8045 C (incl hs hz (by decide))
  · exact noB8132 C (excl hs hz)

theorem noB8134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB8013 C (incl hs hz (by decide))
  · exact noB8133 C (excl hs hz)

theorem noB8135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 33) : False := noB8134 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB8198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,59,43,31,23,11,5,7,17,67,83,331,661] [61,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,11,13] (.B 283 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 283 (.W 353 [3,7] .L) (.W 353 [3,5,7] .L))))) (.B 191 (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)))) (.W 257 [3,5,11,13] (.B 257 (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))))) (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,13] (.W 283 [3,7] .L)) (.W 257 [3,5,13] .L)) (.B 191 (.W 257 [3,5,13] (.B 257 .L (.W 283 [3,5,7] .L))) (.W 257 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB8260 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,43,31,23,11,5,7,17,67,83,331,661] [71,61,53,47,19,29,79] 65) : False := sound C (.B 107 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,11,13] .L) (.B 191 (.W 257 [3,5,11,13] (.W 367 [3,7] .L)) (.W 257 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,13] .L) (.B 191 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L))))) (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,11,13] (.B 257 (.W 353 [3,7] .L) (.W 353 [3,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 353 [3,7] .L) (.W 353 [3,7] .L)))) (.B 191 (.W 257 [3,5,11,13] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,7,11,13] (.B 257 (.W 353 [3,5,7] .L) (.W 353 [3,5,7,17] .L)))))) (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB8261 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,43,31,23,11,5,7,17,67,83,331,661] [61,53,47,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB8198 C (incl hs hz (by decide))
  · exact noB8260 C (excl hs hz)

theorem noB8262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,43,31,23,11,5,7,17,67,83,331,661] [61,53,47,19,29,79] 33) : False := noB8261 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB8263 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB8135 C (incl hs hz (by decide))
  · exact noB8262 C (excl hs hz)

theorem noB8304 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,61,43,31,23,11,5,7,17,67,83,331,661] [59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [5,7,11] (.B 137 (.W 257 [3,11] (.B 283 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))) (.B 191 (.W 257 [3,11] (.B 283 (.B 367 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)) (.W 367 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))))) (.W 129 [5,7,11] (.B 137 (.W 257 [3] .L) (.B 191 (.W 257 [3] (.W 283 [3,5,7] .L)) (.W 257 [3] .L))))) _ _ _ (by decide +kernel) hs


theorem noB8325 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,71,61,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [5,7,11] (.B 229 (.W 257 [3,11] (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L))) (.W 257 [3,11] (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L))))) (.W 129 [5,7,11] (.B 229 (.W 257 [3] .L) (.W 257 [3] .L)))) _ _ _ (by decide +kernel) hs

theorem noB8383 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,59,53,47,19,29,79] 129) : False := sound C (.B 179 (.W 257 [3,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 191 (.B 239 (.W 257 [3,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,11] (.B 257 (.B 283 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 283 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.W 383 [3,5,7,11] .L))))) (.B 239 (.W 257 [3,11] (.B 257 (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.W 257 [3,11] (.B 257 (.B 283 (.W 383 [3,5,7,11] .L) (.W 383 [3,5,7,11] .L)) (.B 283 (.B 359 (.W 487 [3,7] .L) (.W 383 [3,5,7,11] .L)) (.W 359 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8399 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,71,61,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,59,53,47,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,11] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) (.W 257 [3,11] (.B 257 (.W 283 [3,7] .L) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs

theorem noB8461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,43,31,23,11,5,7,17,67,83,331,661] [179,137,107,89,59,53,47,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,11] (.B 257 (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,11] (.B 257 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 283 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L)) (.W 367 [3,5,7] .L)))) (.W 257 [3,11] (.B 257 (.B 283 (.B 367 (.B 383 (.W 487 [3,7,11] .L) (.W 479 [3,5,7,11] .L)) (.W 383 [3,5,7,11] .L)) (.W 367 [3,5,7,11] .L)) (.B 283 (.B 359 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 479 [3,5,7,11] .L) (.W 479 [3,5,7,11] .L)) (.W 383 [3,5,7,11] .L))) (.B 359 (.W 367 [3,7] .L) (.W 367 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,43,31,23,11,5,7,17,67,83,331,661] [191,179,137,107,89,59,53,47,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,5,11] (.B 257 (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,11] (.B 257 (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 257 (.B 283 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)) (.B 269 .L (.B 283 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8502 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,43,31,23,11,5,7,17,67,83,331,661] [179,137,107,89,59,53,47,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB8461 C (incl hs hz (by decide))
  · exact noB8501 C (excl hs hz)

theorem noB8503 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,59,53,47,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB8399 C (incl hs hz (by decide))
  · exact noB8502 C (excl hs hz)

theorem noB8504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,59,53,47,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB8383 C (incl hs hz (by decide))
  · exact noB8503 C (excl hs hz)

theorem noB8505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,59,53,47,19,29,79] 65) : False := noB8504 C (extend (F := [5,7,11]) C hs (by decide +kernel))

theorem noB8581 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,43,31,23,11,5,7,17,67,83,331,661] [127,107,89,59,53,47,19,29,79] 65) : False := sound C (.W 129 [5,7,11] (.B 137 (.B 179 (.W 257 [3] .L) (.B 191 (.B 239 (.W 257 [3] (.W 283 [3,7] .L)) (.W 257 [3] (.B 257 (.W 283 [3,7,11] .L) (.B 283 (.W 383 [3,5,7,11] .L) (.W 383 [3,5,7,11] .L))))) (.B 239 (.W 257 [3] .L) (.W 257 [3,11] (.B 257 .L (.W 283 [3,5,7,11] .L)))))) (.B 179 (.B 191 (.W 257 [3] .L) (.W 257 [3] .L)) (.B 191 (.B 229 (.W 257 [3,11] (.B 257 (.W 283 [3,5,7] .L) (.W 283 [3,5,7] .L))) (.B 239 (.W 257 [3] (.B 257 (.W 283 [3,7] .L) (.W 283 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 283 [3,5,7,11] .L) (.B 283 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))) (.B 229 (.W 257 [3,5,11] (.B 257 .L (.W 283 [5,7] .L))) (.B 239 (.W 257 [3,11] (.B 257 .L (.W 283 [3,5,7] .L))) (.W 257 [3,5,11] (.B 257 .L (.B 269 .L (.W 283 [3,5,7,11] .L)))))))))) _ _ _ (by decide +kernel) hs

theorem noB8582 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB8505 C (incl hs hz (by decide))
  · exact noB8581 C (excl hs hz)

theorem noB8583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,43,31,23,11,5,7,17,67,83,331,661] [89,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB8325 C (incl hs hz (by decide))
  · exact noB8582 C (excl hs hz)

theorem noB8584 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,43,31,23,11,5,7,17,67,83,331,661] [59,53,47,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB8304 C (incl hs hz (by decide))
  · exact noB8583 C (excl hs hz)

theorem noB8634 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,47,19,29,79] 65) : False := sound C (.B 107 (.B 127 (.W 129 [5,7,11] (.W 257 [3,11] (.W 367 [3,5,7] .L))) (.W 129 [5,7,11] (.W 257 [3] .L))) (.B 127 (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3,11] (.B 257 (.W 487 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 191 (.W 257 [3,11] (.B 257 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,11] (.B 257 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))))) (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3] .L) (.W 257 [3,11] .L)) (.B 191 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB8711 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3,11] (.W 487 [3,7,11] .L)) (.B 239 (.W 257 [3,11] (.W 487 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 487 [3,7,11] .L) (.W 383 [3,5,7,11] .L))))) (.B 179 (.W 257 [3,11] .L) (.B 191 (.B 229 (.W 257 [3,11] (.B 257 (.W 457 [3,7] .L) (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 367 [3,7,11] .L) (.W 367 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,11] (.B 257 .L (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.B 257 .L (.W 367 [3,5,7] .L))) (.W 257 [3,11] (.B 257 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))))) (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3] .L) (.W 239 [3] .L)) (.B 179 (.W 257 [3] .L) (.B 191 (.B 229 (.W 257 [3] .L) (.B 239 (.W 257 [3] .L) (.W 257 [3] .L))) (.W 229 [3,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB8757 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,47,19,29,79] 129) : False := sound C (.B 179 (.B 191 (.W 257 [3,11] (.B 257 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L))) (.W 257 [3,11] (.B 257 .L (.W 383 [3,5,7] .L)))) (.B 191 (.B 239 (.W 257 [3,11] (.B 257 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.W 257 [3,5,11] (.B 257 (.W 359 [3,5,7,11] .L) (.B 269 .L (.W 359 [3,5,7,11] .L))))) (.B 239 (.W 257 [3,5,11] (.B 257 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.W 257 [3,5,7,11] (.B 257 (.B 269 .L (.W 359 [3,5,7,11] .L)) (.B 269 .L (.W 359 [3,5,7,11,17] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8819 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,43,31,23,11,5,7,17,67,83,331,661] [137,107,89,71,59,53,47,19,29,79] 129) : False := sound C (.B 179 (.B 191 (.W 257 [3,11] (.B 257 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,11] (.B 257 .L (.W 367 [3,5,7] .L)))) (.B 191 (.B 229 (.W 257 [3,5,7,11] (.B 257 (.W 383 [3,5,7] .L) (.W 383 [3,5,7,17] .L))) (.B 239 (.W 257 [3,5,11] (.B 257 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,7,11] (.B 257 (.B 269 .L (.W 359 [3,5,7,11] .L)) (.B 269 .L (.W 359 [3,5,7,11,17] .L)))))) (.B 229 (.W 257 [3,5,7,11] (.B 257 (.W 383 [3,5,7,17] .L) (.W 383 [3,5,7,17] .L))) (.B 239 (.W 257 [3,5,7,11] (.B 257 (.W 367 [3,5,7] .L) (.W 367 [3,5,7,17] .L))) (.W 257 [3,5,7,11] (.B 257 (.B 269 .L (.W 359 [3,5,7,11,17] .L)) (.B 269 .L (.W 359 [3,5,7,11,17] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB8820 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,47,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB8757 C (incl hs hz (by decide))
  · exact noB8819 C (excl hs hz)

theorem noB8821 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,47,19,29,79] 65) : False := noB8820 C (extend (F := [5,7,11]) C hs (by decide +kernel))

theorem noB8869 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,23,11,5,7,17,67,83,331,661] [127,107,89,71,59,53,47,19,29,79] 65) : False := sound C (.W 129 [5,7,11] (.B 137 (.B 179 (.B 191 (.W 257 [3] .L) (.W 257 [3,11] .L)) (.B 191 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,5,11] (.B 257 .L (.W 269 [3,5,7,11] .L)))) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L)))) (.B 179 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.B 229 (.W 257 [3,5,7,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] (.B 257 .L (.W 269 [3,5,7,11,17] .L))))) (.B 229 (.W 257 [3,5,7,11] .L) (.B 239 (.W 257 [3,5,7,11] .L) (.W 257 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB8870 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB8821 C (incl hs hz (by decide))
  · exact noB8869 C (excl hs hz)

theorem noB8871 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB8711 C (incl hs hz (by decide))
  · exact noB8870 C (excl hs hz)

theorem noB8872 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,23,11,5,7,17,67,83,331,661] [71,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB8634 C (incl hs hz (by decide))
  · exact noB8871 C (excl hs hz)

theorem noB8873 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,23,11,5,7,17,67,83,331,661] [59,53,47,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB8584 C (incl hs hz (by decide))
  · exact noB8872 C (excl hs hz)

theorem noB8874 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,23,11,5,7,17,67,83,331,661] [59,53,47,19,29,79] 33) : False := noB8873 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB8894 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,43,31,23,11,5,7,17,67,83,331,661] [61,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,11,13] .L) (.B 191 (.W 257 [3,11,13] (.W 283 [3,5,7] .L)) (.W 257 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 257 [3,13] .L) (.B 191 (.W 257 [3,13] .L) (.W 257 [3,5,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB8904 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,71,43,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))) (.W 129 [3,5,7] (.W 229 [3,13] .L))) _ _ _ (by decide +kernel) hs

theorem noB8994 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,43,31,23,11,5,7,17,67,83,331,661] [107,89,61,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 179 (.W 257 [3,11,13] .L) (.B 191 (.B 239 (.W 257 [3,11,13] (.W 283 [3,7] .L)) (.W 257 [3,5,11,13] (.B 257 (.W 283 [3,7,11] .L) (.B 283 (.W 383 [3,7,11] .L) (.W 383 [3,5,7,11] .L))))) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 257 .L (.W 283 [3,5,7,11] .L)))))) (.B 179 (.B 191 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 229 (.W 257 [3,5,11,13] (.B 257 (.W 283 [3,5,7] .L) (.W 283 [3,5,7] .L))) (.B 239 (.W 257 [3,5,11,13] (.B 257 (.W 283 [3,7] .L) (.W 283 [3,5,7] .L))) (.W 257 [3,5,11,13] (.B 257 (.W 283 [3,5,7,11] .L) (.B 283 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 257 .L (.W 269 [3,5,7,11] .L))))))))) (.W 129 [3,5,7] (.B 137 (.B 179 (.W 257 [3,13] .L) (.B 191 (.W 239 [3,5,13] .L) (.W 239 [3,5,11,13] .L))) (.B 179 (.W 191 [3,5,13] .L) (.B 191 (.B 229 (.W 257 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)) (.W 229 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB8995 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,43,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB8904 C (incl hs hz (by decide))
  · exact noB8994 C (excl hs hz)

theorem noB8996 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,43,31,23,11,5,7,17,67,83,331,661] [61,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB8894 C (incl hs hz (by decide))
  · exact noB8995 C (excl hs hz)

theorem noB9026 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,43,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,47,19,29,79] 65) : False := sound C (.B 107 (.B 127 (.W 129 [3,5,7] (.W 257 [3,11,13] .L)) (.W 129 [3,5,7] (.W 257 [3,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,11,13] .L) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB9060 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,43,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,11,13] .L) (.W 239 [3,5,11,13] .L)) (.B 179 (.W 257 [3,11,13] .L) (.B 191 (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 229 (.W 257 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)))))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,13] .L) (.B 179 (.W 257 [3,13] .L) (.W 191 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB9127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,47,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 179 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 257 .L (.W 269 [3,7,11] .L)))) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] .L)))) (.B 179 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 229 (.W 257 [3,5,7,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] (.B 257 .L (.W 269 [3,5,7,11,17] .L))))) (.B 229 (.W 257 [3,5,7,11,13] .L) (.B 239 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L))))))) (.W 129 [3,5,7] (.B 137 (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,7,11,13] .L))) (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 229 [3,5,7,11,13] .L) (.W 229 [3,5,7,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB9128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB9060 C (incl hs hz (by decide))
  · exact noB9127 C (excl hs hz)

theorem noB9129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB9026 C (incl hs hz (by decide))
  · exact noB9128 C (excl hs hz)

theorem noB9130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [61,59,53,47,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB8996 C (incl hs hz (by decide))
  · exact noB9129 C (excl hs hz)

theorem noB9131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [61,59,53,47,19,29,79] 33) : False := noB9130 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB9132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [59,53,47,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB8874 C (incl hs hz (by decide))
  · exact noB9131 C (excl hs hz)

theorem noB9133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [53,47,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB8263 C (incl hs hz (by decide))
  · exact noB9132 C (excl hs hz)

theorem noB9134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [47,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB7735 C (incl hs hz (by decide))
  · exact noB9133 C (excl hs hz)

theorem noB9135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,23,11,5,7,17,67,83,331,661] [19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB6945 C (incl hs hz (by decide))
  · exact noB9134 C (excl hs hz)

theorem noB9182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,47,31,23,11,5,7,17,67,83,331,661] [43,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3] (.B 127 (.W 129 [3,7,11] (.B 211 (.W 257 [3,5,11] (.B 367 (.B 421 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 421 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 367 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))))) (.W 129 [3,7,11] (.B 211 (.W 257 [3,5,11] (.W 367 [3,5,7] .L)) (.W 257 [3,5,11] (.W 367 [3,5,7] .L)))))) (.W 65 [3] (.B 127 (.W 129 [3,7] (.B 211 (.W 257 [3,5,11,13] (.W 367 [3,5,7] .L)) (.W 257 [3,5,11,13] (.W 367 [3,5,7] .L)))) (.W 129 [3,7] (.B 211 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB9244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,61,53,47,31,23,11,5,7,17,67,83,331,661] [59,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.B 211 (.W 257 [3,7,11] (.W 421 [3,7] .L)) (.W 257 [3,7,11] (.W 487 [3,7] .L))) (.B 191 (.B 211 (.W 257 [3,7,11] (.B 367 (.B 421 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.W 421 [3,7] .L))) (.W 257 [3,7,11] (.W 367 [3,7] .L))) (.B 211 (.W 257 [3,7,11] (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,7,11] (.B 281 (.W 367 [3,7] .L) (.B 317 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)))))))) (.W 129 [3,5,7,11] (.B 137 (.B 211 (.W 257 [3,7,11] (.W 421 [3,7] .L)) (.W 257 [3,7,11] .L)) (.B 191 (.B 211 (.W 257 [3,7,11] (.W 367 [3,7] .L)) (.W 257 [3,7,11] (.W 367 [3,7] .L))) (.B 211 (.W 257 [3,7,11] (.W 281 [3,5,7] .L)) (.W 257 [3,7,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB9335 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,47,31,23,11,5,7,17,67,83,331,661] [109,59,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 211 (.B 229 (.W 257 [3,11] (.W 421 [3,7] .L)) (.W 257 [3,11] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,11] (.W 457 [3,7] .L)) (.W 257 [3,11] (.W 367 [3,7,11] .L)))) (.B 137 (.B 211 (.W 257 [3,5,11] (.W 421 [3,7,11] .L)) (.W 257 [3,5,11] (.W 439 [3,7,11] .L))) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,11] (.W 421 [3,7] .L)) (.W 257 [3,5,11] (.B 367 (.W 421 [3,7,11] .L) (.W 421 [3,5,7,11] .L)))) (.B 229 (.W 257 [3,5,11] (.W 457 [3,7] .L)) (.W 257 [3,5,11] (.W 367 [3,5,7,11] .L)))) (.B 211 (.B 229 (.W 257 [3,5,11] (.B 263 (.W 421 [3,7] .L) (.B 281 (.W 421 [3,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,5,11] (.W 367 [3,5,7] .L)) (.W 257 [3,5,11] (.B 263 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L)))))) (.B 229 (.W 257 [3,5,11] (.B 263 (.W 457 [3,7] .L) (.B 281 (.W 457 [3,7] .L) (.W 317 [3,5,7] .L)))) (.B 239 (.W 257 [3,5,11] (.W 367 [3,5,7] .L)) (.W 257 [3,5,11] (.B 263 (.W 367 [3,7,11] .L) (.B 281 (.W 367 [3,5,7,11] .L) (.W 317 [3,5,7,11] .L))))))))))) _ _ _ (by decide +kernel) hs

theorem noB9392 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,31,23,11,5,7,17,67,83,331,661] [127,109,59,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 211 (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 137 (.B 211 (.W 257 [3,5,11] (.W 421 [3,7,11] .L)) (.W 257 [3,5,11] .L)) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,11] (.W 421 [3,7] .L)) (.W 257 [3,5,11] (.W 367 [3,5,7,11] .L))) (.B 229 (.W 257 [3,5,11] (.W 457 [3,7] .L)) (.W 257 [3,5,11] (.W 367 [3,5,7,11] .L)))) (.B 211 (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 .L (.W 281 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB9393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,31,23,11,5,7,17,67,83,331,661] [109,59,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB9335 C (incl hs hz (by decide))
  · exact noB9392 C (excl hs hz)

theorem noB9394 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,31,23,11,5,7,17,67,83,331,661] [59,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB9244 C (incl hs hz (by decide))
  · exact noB9393 C (excl hs hz)

theorem noB9395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,31,23,11,5,7,17,67,83,331,661] [59,43,19,29,79] 33) : False := noB9394 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB9430 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,53,47,31,23,11,5,7,17,67,83,331,661] [61,59,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 211 (.W 257 [3,7,11,13] (.W 421 [3,7] .L)) (.W 257 [3,7,11,13] .L)) (.B 191 (.B 211 (.W 257 [3,7,11,13] (.W 367 [3,7] .L)) (.W 257 [3,7,11,13] (.W 367 [3,7] .L))) (.B 211 (.W 257 [3,5,7,11,13] (.W 281 [3,5,7] .L)) (.W 257 [3,5,7,11,13] .L))))) (.W 129 [3,5,7] (.B 137 (.W 211 [3,7,11,13] .L) (.B 191 (.B 211 (.W 257 [3,7,11,13] .L) (.W 257 [3,7,11,13] .L)) (.W 211 [3,5,7,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB9505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,23,11,5,7,17,67,83,331,661] [109,61,59,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.B 211 (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))) (.B 137 (.B 211 (.W 257 [3,5,11,13] (.W 421 [3,7,11] .L)) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,11,13] (.W 421 [3,7] .L)) (.W 257 [3,5,11,13] (.W 367 [3,5,7,11] .L))) (.B 229 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.W 367 [3,5,7,11] .L)))) (.B 211 (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 263 .L (.W 281 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))))) (.W 129 [3,5,7] (.B 131 (.W 211 [3,11,13] .L) (.B 137 (.W 211 [3,5,11,13] .L) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.W 229 [3,5,11,13] .L)) (.W 211 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB9506 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,23,11,5,7,17,67,83,331,661] [61,59,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB9430 C (incl hs hz (by decide))
  · exact noB9505 C (excl hs hz)

theorem noB9507 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,23,11,5,7,17,67,83,331,661] [61,59,43,19,29,79] 33) : False := noB9506 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB9508 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,23,11,5,7,17,67,83,331,661] [59,43,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB9395 C (incl hs hz (by decide))
  · exact noB9507 C (excl hs hz)

theorem noB9509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,23,11,5,7,17,67,83,331,661] [43,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB9182 C (incl hs hz (by decide))
  · exact noB9508 C (excl hs hz)

theorem noB9606 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 129) : False := sound C (.B 131 (.W 257 [3,5,11] (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)))) (.B 137 (.W 257 [3,5,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 191 (.W 257 [3,5,11] (.B 283 (.B 367 (.B 487 (.W 513 [3,7] (.W 733 [3,5,7,19,23] .L)) (.W 513 [3,7] .L)) (.W 487 [3,5,7] .L)) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 263 (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 281 (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 367 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 283 (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L)))) (.B 353 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,5,7] .L) (.W 487 [3,5,7] .L))))))))))) _ _ _ (by decide +kernel) hs

theorem noB9607 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,59,47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 65) : False := noB9606 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB9647 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,31,23,11,5,7,17,67,83,331,661] [127,53,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.W 257 [3,5,11] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) (.B 137 (.W 257 [3,5,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.B 191 (.W 257 [3,5,11] (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,11] (.B 263 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 281 (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB9648 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB9607 C (incl hs hz (by decide))
  · exact noB9647 C (excl hs hz)

theorem noB9656 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,59,47,31,23,11,5,7,17,67,83,331,661] [71,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,7,11] (.W 257 [3,5,11] (.W 367 [3,5,7] .L))) (.W 129 [3,7,11] (.W 257 [3,5,11] .L))) _ _ _ (by decide +kernel) hs

theorem noB9692 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [131,127,61,59,47,31,23,11,5,7,17,67,83,331,661] [107,71,53,43,19,29,79] 129) : False := sound C (.B 137 (.B 191 (.W 257 [3,5,11] (.W 487 [3,7] .L)) (.W 257 [3,5,11] (.B 281 (.W 487 [3,7] .L) (.B 353 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.W 257 [3,5,11] (.B 281 (.W 367 [3,7] .L) (.B 353 (.W 367 [3,7] .L) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L))))) (.W 257 [3,5,11] (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs


theorem noB9764 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,31,23,11,5,7,17,67,83,331,661] [131,107,71,53,43,19,29,79] 129) : False := sound C (.B 137 (.B 191 (.W 257 [3,5,11] (.B 263 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.B 353 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L))))) (.B 197 (.W 257 [3,5,11] (.W 487 [3,7] .L)) (.W 257 [3,5,11] (.B 263 (.B 281 (.W 487 [3,7] .L) (.W 353 [3,5,7] .L)) (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)))))) (.B 191 (.B 197 (.W 257 [3,5,11] (.W 367 [3,7] .L)) (.W 257 [3,5,11] (.B 263 (.B 281 (.W 367 [3,7] .L) (.B 353 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L))) (.B 281 (.W 353 [3,5,7] .L) (.B 353 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))))) (.B 197 (.W 257 [3,5,11] (.B 281 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,11] (.B 263 (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)) (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB9765 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,31,23,11,5,7,17,67,83,331,661] [107,71,53,43,19,29,79] 129) : False := by
  by_cases hz : 131 ∈ P
  · exact noB9692 C (incl hs hz (by decide))
  · exact noB9764 C (excl hs hz)

theorem noB9766 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,59,47,31,23,11,5,7,17,67,83,331,661] [107,71,53,43,19,29,79] 65) : False := noB9765 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB9828 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,31,23,11,5,7,17,67,83,331,661] [127,107,71,53,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 191 (.W 257 [3,5,11] (.W 487 [3,7] .L)) (.W 257 [3,5,11] (.W 281 [3,5,7] .L))) (.B 191 (.W 257 [3,5,11] (.B 281 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,11] (.W 281 [3,5,7] .L)))) (.B 137 (.B 191 (.W 257 [3,5,11] (.B 263 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.W 353 [3,5,7] .L)))) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7] .L) (.W 281 [3,5,7] .L))))) (.B 191 (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7] .L) (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7] .L) (.W 281 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB9829 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,31,23,11,5,7,17,67,83,331,661] [107,71,53,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB9766 C (incl hs hz (by decide))
  · exact noB9828 C (excl hs hz)

theorem noB9830 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,31,23,11,5,7,17,67,83,331,661] [71,53,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB9656 C (incl hs hz (by decide))
  · exact noB9829 C (excl hs hz)

theorem noB9831 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB9648 C (incl hs hz (by decide))
  · exact noB9830 C (excl hs hz)

theorem noB9832 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 33) : False := noB9831 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB9879 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,59,47,31,23,11,5,7,17,67,83,331,661] [61,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.W 257 [3,5,11,13] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) (.B 137 (.W 257 [3,5,11,13] (.B 283 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.B 191 (.W 257 [3,5,11,13] (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,11,13] (.B 263 (.W 283 [3,7] .L) (.B 281 (.W 283 [3,5,7] .L) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))))))) (.W 129 [3,5,7] (.B 131 (.W 257 [3,5,11,13] .L) (.B 137 (.W 257 [3,5,11,13] .L) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB9886 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,59,47,31,23,11,5,7,17,67,83,331,661] [71,61,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,7] (.W 257 [3,5,11,13] .L)) (.W 129 [3,7] (.W 257 [3,5,11,13] .L))) _ _ _ (by decide +kernel) hs

theorem noB9980 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,23,11,5,7,17,67,83,331,661] [107,71,61,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.B 191 (.W 257 [3,5,11,13] (.W 513 [3,7] .L)) (.W 257 [3,5,11,13] (.W 281 [3,7] .L))) (.B 191 (.W 257 [3,5,11,13] (.B 281 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,11,13] (.W 281 [3,5,7] .L)))) (.B 137 (.B 191 (.W 257 [3,5,11,13] (.B 263 (.W 513 [3,7] .L) (.B 281 (.W 513 [3,7] .L) (.W 353 [3,7] .L)))) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 263 .L (.W 281 [3,5,7] .L))))) (.B 191 (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 263 (.W 281 [3,5,7] .L) (.B 281 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.B 263 .L (.W 281 [3,5,7] .L)))))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 191 (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB9981 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,23,11,5,7,17,67,83,331,661] [71,61,53,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB9886 C (incl hs hz (by decide))
  · exact noB9980 C (excl hs hz)

theorem noB9982 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,23,11,5,7,17,67,83,331,661] [61,53,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB9879 C (incl hs hz (by decide))
  · exact noB9981 C (excl hs hz)

theorem noB9983 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,23,11,5,7,17,67,83,331,661] [61,53,43,19,29,79] 33) : False := noB9982 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB9984 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB9832 C (incl hs hz (by decide))
  · exact noB9983 C (excl hs hz)

theorem noB9995 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,61,47,31,23,11,5,7,17,67,83,331,661] [59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,7,11] (.W 257 [3,5,11] (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 129 [3,7,11] (.W 257 [3,5,11] .L))) _ _ _ (by decide +kernel) hs

theorem noB10085 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,71,61,47,31,23,11,5,7,17,67,83,331,661] [89,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,7,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,7,11] (.B 281 (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.W 257 [3,7,11] (.B 281 (.B 283 (.B 367 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.W 367 [3,7] .L)) (.B 283 (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L))) (.B 367 (.B 383 (.W 487 [3,7] .L) (.W 487 [3,5,7] .L)) (.W 383 [3,5,7] .L))))) (.W 257 [3,7,11] (.B 281 (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))))) (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,7,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,7,11] (.W 281 [3,5,7] .L))) (.B 191 (.W 257 [3,7,11] (.B 281 (.W 283 [3,7] .L) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,7,11] (.W 281 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB10141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [131,127,71,61,47,31,23,11,5,7,17,67,83,331,661] [109,89,59,53,43,19,29,79] 129) : False := sound C (.B 137 (.W 257 [3,11] (.B 283 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L))) (.B 191 (.B 229 (.W 257 [3,11] (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L))) (.W 257 [3,11] (.B 283 (.B 367 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.W 367 [3,7,11] .L)))) (.B 229 (.W 257 [3,11] (.B 281 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,11] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) (.W 257 [3,11] (.B 281 (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)) (.B 283 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB10173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,71,61,47,31,23,11,5,7,17,67,83,331,661] [131,109,89,59,53,43,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11] (.B 283 (.W 439 [3,7,11] .L) (.W 439 [3,7,11] .L))) (.B 239 (.W 257 [3,5,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,5,11] (.B 263 (.B 283 (.W 487 [3,7,11] .L) (.W 487 [3,7,11] .L)) (.B 281 (.B 283 (.W 439 [3,7,11] .L) (.W 439 [3,7,11] .L)) (.B 283 (.W 383 [3,5,7,11] .L) (.W 383 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB10179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,71,61,47,31,23,11,5,7,17,67,83,331,661] [137,131,109,89,59,53,43,19,29,79] 129) : False := sound C (.W 257 [3,5,11] (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) _ _ _ (by decide +kernel) hs

theorem noB10229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [191,127,71,61,47,31,23,11,5,7,17,67,83,331,661] [179,137,131,109,89,59,53,43,19,29,79] 129) : False := sound C (.B 229 (.W 257 [3,5,11] (.B 263 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 281 (.B 283 (.W 457 [3,7] .L) (.W 457 [3,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 239 (.W 257 [3,5,11] (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,11] (.B 263 (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)) (.B 281 (.B 283 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L)) (.B 283 (.B 367 (.B 383 (.W 439 [3,7,11] .L) (.W 439 [3,5,7,11] .L)) (.W 383 [3,5,7,11] .L)) (.W 367 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB10305 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,31,23,11,5,7,17,67,83,331,661] [191,179,137,131,109,89,59,53,43,19,29,79] 129) : False := sound C (.B 197 (.B 229 (.W 257 [3,11] (.W 283 [3,7] .L)) (.W 257 [3,11] (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)))) (.B 229 (.W 257 [3,5,11] (.B 263 (.B 281 (.W 283 [3,7] .L) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.B 281 (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)) (.B 283 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 239 (.W 257 [3,5,11] (.B 263 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 281 (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))) (.W 257 [3,5,11] (.B 263 (.B 281 (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)) (.B 283 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L))) (.B 281 (.B 283 (.W 367 [3,5,7,11] .L) (.W 367 [3,5,7,11] .L)) (.B 283 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB10306 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,31,23,11,5,7,17,67,83,331,661] [179,137,131,109,89,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 191 ∈ P
  · exact noB10229 C (incl hs hz (by decide))
  · exact noB10305 C (excl hs hz)

theorem noB10307 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,31,23,11,5,7,17,67,83,331,661] [137,131,109,89,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB10179 C (incl hs hz (by decide))
  · exact noB10306 C (excl hs hz)

theorem noB10308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,31,23,11,5,7,17,67,83,331,661] [131,109,89,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB10173 C (incl hs hz (by decide))
  · exact noB10307 C (excl hs hz)

theorem noB10309 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,31,23,11,5,7,17,67,83,331,661] [109,89,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 131 ∈ P
  · exact noB10141 C (incl hs hz (by decide))
  · exact noB10308 C (excl hs hz)

theorem noB10310 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,47,31,23,11,5,7,17,67,83,331,661] [109,89,59,53,43,19,29,79] 65) : False := noB10309 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB10382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,31,23,11,5,7,17,67,83,331,661] [127,109,89,59,53,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3,11] (.W 283 [3,7,11] .L)) (.B 191 (.B 229 (.W 257 [3,11] (.W 283 [3,7] .L)) (.W 257 [3,11] (.B 283 (.W 367 [3,7,11] .L) (.W 367 [3,7,11] .L)))) (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 281 [3,5,7,11] .L)))))) (.B 137 (.B 191 (.W 257 [3,5,11] (.W 283 [3,7,11] .L)) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7,11] .L)))) (.B 179 (.W 257 [3,5,11] .L) (.B 191 (.B 229 (.W 257 [3,5,11] (.B 263 .L (.W 281 [3,5,7] .L))) (.B 239 (.W 257 [3,5,11] (.W 283 [3,5,7] .L)) (.W 257 [3,5,11] (.B 263 (.W 283 [3,7,11] .L) (.B 281 (.W 283 [3,5,7,11] .L) (.W 283 [3,5,7,11] .L)))))) (.B 197 (.W 229 [3,11] .L) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7,11] .L)))))))))) _ _ _ (by decide +kernel) hs

theorem noB10383 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,31,23,11,5,7,17,67,83,331,661] [109,89,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB10310 C (incl hs hz (by decide))
  · exact noB10382 C (excl hs hz)

theorem noB10384 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,31,23,11,5,7,17,67,83,331,661] [89,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB10085 C (incl hs hz (by decide))
  · exact noB10383 C (excl hs hz)

theorem noB10385 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,31,23,11,5,7,17,67,83,331,661] [59,53,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB9995 C (incl hs hz (by decide))
  · exact noB10384 C (excl hs hz)

theorem noB10462 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,47,31,23,11,5,7,17,67,83,331,661] [71,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3,11] (.W 487 [3,5,7] .L)) (.B 191 (.W 257 [3,11] (.W 367 [3,5,7] .L)) (.W 257 [3,11] (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))) (.B 137 (.B 191 (.W 257 [3,5,11] (.W 487 [3,5,7] .L)) (.W 257 [3,5,11] (.B 263 (.W 487 [3,5,7] .L) (.B 281 (.W 487 [3,5,7] .L) (.W 383 [3,5,7] .L))))) (.B 191 (.W 257 [3,5,11] (.B 263 (.W 367 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))))))))) (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3,11] .L) (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 137 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.W 257 [3,5,11] .L) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB10539 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,47,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [3,5,7,11] (.B 137 (.W 257 [3,7,11] (.W 487 [3,7] .L)) (.B 191 (.W 257 [3,7,11] (.W 367 [3,7] .L)) (.W 257 [3,7,11] (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)))))) (.W 129 [3,5,7,11] (.B 137 (.W 257 [3,7,11] .L) (.B 191 (.W 257 [3,7,11] .L) (.W 257 [3,7,11] .L))))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 229 (.W 257 [3,11] (.W 457 [3,7] .L)) (.W 257 [3,11] (.W 367 [3,7,11] .L))) (.B 137 (.W 257 [3,5,11] (.W 439 [3,7,11] .L)) (.B 191 (.B 229 (.W 257 [3,5,11] (.W 457 [3,7] .L)) (.W 257 [3,5,11] (.W 367 [3,5,7,11] .L))) (.B 229 (.W 257 [3,5,11] (.W 263 [3,5,7] .L)) (.B 239 (.W 257 [3,5,11] (.W 367 [3,5,7] .L)) (.W 257 [3,5,11] (.B 263 (.W 367 [3,7,11] .L) (.W 281 [3,5,7,11] .L))))))))) (.W 129 [3,5,7,11] (.B 131 (.W 229 [3,11] .L) (.B 137 (.W 257 [3,5,11] .L) (.B 191 (.B 229 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.W 229 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB10582 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,61,47,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,7,11] (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.W 257 [3,5,7,11] (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 191 (.W 257 [3,5,7,11] (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,7,11] (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7,17] .L)))))) (.W 129 [3,5,7,11] (.B 137 (.B 191 (.W 257 [3,7,11] (.W 281 [3,5,7] .L)) (.W 257 [3,5,7,11] .L)) (.B 191 (.W 257 [3,5,7,11] (.W 281 [3,5,7] .L)) (.W 257 [3,5,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB10662 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [131,127,61,47,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,59,53,43,19,29,79] 129) : False := sound C (.B 137 (.B 179 (.W 257 [3,11] (.W 487 [3,7] .L)) (.B 191 (.B 239 (.W 257 [3,11] (.W 487 [3,7] .L)) (.W 257 [3,11] (.B 281 (.W 487 [3,7,11] .L) (.W 383 [3,5,7,11] .L)))) (.B 239 (.W 257 [3,11] (.B 281 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L))) (.W 257 [3,11] (.B 281 (.W 383 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))) (.B 179 (.B 191 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.W 281 [3,5,7] .L))) (.B 191 (.B 229 (.W 257 [3,11] (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,11] (.B 281 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11] (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L))) (.B 239 (.W 257 [3,11] (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L))) (.W 257 [3,5,11] (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB10725 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [137,127,61,47,31,23,11,5,7,17,67,83,331,661] [131,109,107,89,71,59,53,43,19,29,79] 129) : False := sound C (.B 179 (.B 191 (.W 257 [3,5,11] (.W 487 [3,7] .L)) (.W 257 [3,5,11] (.W 263 [3,5,7] .L))) (.B 191 (.B 197 (.W 257 [3,11] (.W 487 [3,7,11] .L)) (.B 239 (.W 257 [3,5,11] (.B 263 (.W 487 [3,7] .L) (.B 281 (.W 487 [3,7] .L) (.W 383 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 263 (.B 281 (.W 487 [3,7,11] .L) (.W 383 [3,5,7,11] .L)) (.B 281 (.W 383 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))) (.B 197 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 281 [3,5,7,11] .L))) (.B 239 (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7] .L) (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7,11] .L) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB10738 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [179,127,61,47,31,23,11,5,7,17,67,83,331,661] [137,131,109,107,89,71,59,53,43,19,29,79] 129) : False := sound C (.B 191 (.W 257 [3,5,11] (.B 263 (.W 367 [3,7] .L) (.W 281 [3,5,7] .L))) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7] .L)))) _ _ _ (by decide +kernel) hs

theorem noB10834 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,31,23,11,5,7,17,67,83,331,661] [179,137,131,109,107,89,71,59,53,43,19,29,79] 129) : False := sound C (.B 191 (.B 197 (.B 229 (.W 257 [3,11] (.W 281 [3,5,7] .L)) (.B 239 (.W 257 [3,11] (.W 367 [3,7] .L)) (.W 257 [3,11] (.W 281 [3,5,7,11] .L)))) (.B 229 (.W 257 [3,5,11] (.B 263 (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)) (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7] .L)))) (.B 239 (.W 257 [3,5,11] (.B 263 (.B 281 (.W 367 [3,7] .L) (.W 367 [3,5,7] .L)) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 263 (.B 281 (.W 367 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11] .L)))))))) (.B 197 (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 281 [3,5,7,11] .L)))) (.B 229 (.W 257 [3,5,7,11] (.B 263 (.W 281 [3,5,7] .L) (.B 281 (.W 383 [3,5,7] .L) (.W 383 [3,5,7,17] .L)))) (.B 239 (.W 257 [3,5,11] (.B 263 (.W 281 [3,5,7] .L) (.B 281 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,7,11] (.B 263 (.B 269 .L (.W 281 [3,5,7,11] .L)) (.B 269 .L (.B 281 (.W 359 [3,5,7,11] .L) (.W 359 [3,5,7,11,17] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB10835 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,31,23,11,5,7,17,67,83,331,661] [137,131,109,107,89,71,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 179 ∈ P
  · exact noB10738 C (incl hs hz (by decide))
  · exact noB10834 C (excl hs hz)

theorem noB10836 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,31,23,11,5,7,17,67,83,331,661] [131,109,107,89,71,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 137 ∈ P
  · exact noB10725 C (incl hs hz (by decide))
  · exact noB10835 C (excl hs hz)

theorem noB10837 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 131 ∈ P
  · exact noB10662 C (incl hs hz (by decide))
  · exact noB10836 C (excl hs hz)

theorem noB10838 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,47,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,59,53,43,19,29,79] 65) : False := noB10837 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB10878 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [131,61,47,31,23,11,5,7,17,67,83,331,661] [127,109,107,89,71,59,53,43,19,29,79] 129) : False := sound C (.B 137 (.B 179 (.W 257 [3,11] .L) (.B 191 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 281 [3,5,7,11] .L))) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))) (.B 179 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 191 (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 281 [3,5,7,11] .L)))) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB10936 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [131,127,109,107,89,71,59,53,43,19,29,79] 129) : False := sound C (.B 137 (.B 179 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.B 197 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7,11] .L)))) (.B 197 (.W 239 [3,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.B 179 (.B 191 (.W 257 [3,5,11] .L) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))) (.B 191 (.B 197 (.W 229 [3,11] .L) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7,11] .L))))) (.B 197 (.W 229 [3,11] .L) (.B 229 (.W 257 [3,5,7,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB10937 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [127,109,107,89,71,59,53,43,19,29,79] 129) : False := by
  by_cases hz : 131 ∈ P
  · exact noB10878 C (incl hs hz (by decide))
  · exact noB10936 C (excl hs hz)

theorem noB10938 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [127,109,107,89,71,59,53,43,19,29,79] 65) : False := noB10937 C (extend (F := [3,5,7,11]) C hs (by decide +kernel))

theorem noB10939 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB10838 C (incl hs hz (by decide))
  · exact noB10938 C (excl hs hz)

theorem noB10940 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB10582 C (incl hs hz (by decide))
  · exact noB10939 C (excl hs hz)

theorem noB10941 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB10539 C (incl hs hz (by decide))
  · exact noB10940 C (excl hs hz)

theorem noB10942 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [71,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB10462 C (incl hs hz (by decide))
  · exact noB10941 C (excl hs hz)

theorem noB10943 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [59,53,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB10385 C (incl hs hz (by decide))
  · exact noB10942 C (excl hs hz)

theorem noB10944 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,23,11,5,7,17,67,83,331,661] [59,53,43,19,29,79] 33) : False := noB10943 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB10951 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,47,31,23,11,5,7,17,67,83,331,661] [61,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,7] (.W 257 [3,5,11,13] .L)) (.W 129 [3,7] (.W 257 [3,5,11,13] .L))) _ _ _ (by decide +kernel) hs

theorem noB10989 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,71,47,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,7,11,13] (.B 283 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.W 257 [3,5,7,11,13] (.W 281 [3,5,7] .L))) (.B 191 (.W 257 [3,5,7,11,13] (.B 281 (.W 283 [3,7] .L) (.B 283 (.W 367 [3,5,7] .L) (.W 367 [3,5,7] .L)))) (.W 257 [3,5,7,11,13] (.W 281 [3,5,7] .L))))) (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)) (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB11086 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,31,23,11,5,7,17,67,83,331,661] [109,89,61,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,11,13] (.W 283 [3,7,11] .L)) (.B 191 (.B 229 (.W 257 [3,11,13] (.W 283 [3,7] .L)) (.W 257 [3,11,13] (.W 283 [3,7,11] .L))) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] (.W 281 [3,5,7,11] .L)))))) (.B 137 (.B 191 (.W 257 [3,5,11,13] (.W 283 [3,7,11] .L)) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.W 263 [3,5,7,11] .L)))) (.B 179 (.W 257 [3,5,11,13] .L) (.B 191 (.B 229 (.W 257 [3,5,11,13] (.B 263 .L (.W 281 [3,5,7] .L))) (.B 239 (.W 257 [3,5,11,13] (.W 283 [3,5,7] .L)) (.W 257 [3,5,11,13] (.B 263 (.W 283 [3,7,11] .L) (.W 281 [3,5,7,11] .L))))) (.B 197 (.W 229 [3,11,13] .L) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.W 263 [3,5,7,11] .L)))))))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,11,13] .L) (.B 191 (.W 229 [3,11,13] .L) (.W 229 [3,5,11,13] .L))) (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)) (.B 179 (.W 257 [3,5,11,13] .L) (.B 191 (.B 229 (.W 257 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)) (.B 197 (.W 229 [3,11,13] .L) (.W 229 [3,5,11,13] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB11087 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB10989 C (incl hs hz (by decide))
  · exact noB11086 C (excl hs hz)

theorem noB11088 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,47,31,23,11,5,7,17,67,83,331,661] [61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB10951 C (incl hs hz (by decide))
  · exact noB11087 C (excl hs hz)

theorem noB11125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,47,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,11,13] .L) (.B 191 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] .L) (.B 197 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L)))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,11,13] .L) (.W 191 [3,5,11,13] .L)) (.B 137 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB11167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,47,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,7,11,13] .L) (.B 191 (.W 257 [3,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 257 [3,7,11,13] .L) (.W 191 [3,5,7,11,13] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 229 [3,11,13] .L) (.B 137 (.W 257 [3,5,11,13] .L) (.B 191 (.B 229 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.W 229 [3,5,11,13] .L))))) (.W 129 [3,5,7] (.B 131 (.W 229 [3,11,13] .L) (.B 137 (.W 257 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB11194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,47,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,7,11,13] (.W 281 [3,7] .L)) (.W 257 [3,5,7,11,13] .L)) (.B 191 (.W 257 [3,5,7,11,13] (.W 281 [3,5,7] .L)) (.W 257 [3,5,7,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)) (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L))))) _ _ _ (by decide +kernel) hs


theorem noB11291 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,47,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,61,59,53,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 131 (.B 137 (.B 179 (.W 257 [3,11,13] .L) (.B 191 (.B 239 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))) (.B 179 (.B 191 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))) (.B 137 (.B 179 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.B 197 (.W 257 [3,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 197 (.W 239 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))))) (.B 179 (.B 191 (.W 257 [3,5,11,13] .L) (.B 197 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 191 (.B 197 (.W 229 [3,5,11,13] .L) (.B 229 (.W 257 [3,5,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] (.W 263 [3,5,7,11] .L))))) (.B 197 (.W 229 [3,5,11,13] .L) (.B 229 (.W 257 [3,5,7,11,13] .L) (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB11339 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [127,109,107,89,71,61,59,53,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7] (.B 131 (.B 137 (.B 179 (.W 257 [3,11,13] .L) (.B 191 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L))) (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,11,13] .L)))) (.B 137 (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.B 197 (.W 257 [3,11,13] .L) (.W 239 [3,5,11,13] .L)) (.B 197 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)))) (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.B 197 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,11,13] .L)) (.B 197 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,7,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB11340 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB11291 C (incl hs hz (by decide))
  · exact noB11339 C (excl hs hz)

theorem noB11341 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB11194 C (incl hs hz (by decide))
  · exact noB11340 C (excl hs hz)

theorem noB11342 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB11167 C (incl hs hz (by decide))
  · exact noB11341 C (excl hs hz)

theorem noB11343 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB11125 C (incl hs hz (by decide))
  · exact noB11342 C (excl hs hz)

theorem noB11344 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [61,59,53,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB11088 C (incl hs hz (by decide))
  · exact noB11343 C (excl hs hz)

theorem noB11345 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [61,59,53,43,19,29,79] 33) : False := noB11344 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB11346 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [59,53,43,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB10944 C (incl hs hz (by decide))
  · exact noB11345 C (excl hs hz)

theorem noB11347 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [53,43,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB9984 C (incl hs hz (by decide))
  · exact noB11346 C (excl hs hz)

theorem noB11348 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,11,5,7,17,67,83,331,661] [43,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB9509 C (incl hs hz (by decide))
  · exact noB11347 C (excl hs hz)

theorem noB11435 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,31,23,11,5,7,17,67,83,331,661] [47,43,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3] (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 211 (.W 257 [3,5,11] (.W 367 [3,7] .L)) (.W 257 [3,5,11] (.W 367 [3,7] .L))) (.B 137 (.B 211 (.W 257 [3,5,11] (.W 421 [3,7] .L)) (.W 257 [3,5,11] (.W 487 [3,7] .L))) (.B 191 (.B 211 (.W 257 [3,5,11] (.W 367 [3,5,7] .L)) (.W 257 [3,5,11] (.W 367 [3,5,7] .L))) (.B 211 (.W 257 [3,5,11] (.B 263 (.W 367 [3,7] .L) (.W 353 [3,5,7] .L))) (.W 257 [3,5,11] (.B 263 .L (.W 317 [3,5,7] .L)))))))) (.W 129 [3,5,7,11] (.B 131 (.W 211 [3,5] .L) (.B 137 (.W 211 [3,5] .L) (.B 191 (.B 211 (.W 257 [3,5] .L) (.W 257 [3,5] .L)) (.B 211 (.W 257 [3,5] .L) (.W 257 [3,5] .L)))))))) (.W 65 [3] (.B 127 (.W 129 [3,5,7] (.B 131 (.W 211 [3,5,11,13] .L) (.B 137 (.W 211 [3,5,11,13] .L) (.B 191 (.B 211 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 211 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))) (.W 129 [3,5,7] (.B 131 (.W 211 [3,5,13] .L) (.B 137 (.W 211 [3,5,13] .L) (.W 191 [3,5,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB11466 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,53,31,23,11,5,7,17,67,83,331,661] [59,47,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [3,7,11] (.B 211 (.W 257 [3,7,11] (.W 283 [3,7] .L)) (.W 257 [3,7,11] (.W 283 [3,7] .L)))) (.W 129 [3,7,11] (.W 211 [3,7] .L))) (.B 127 (.W 129 [3,7,11] (.B 211 (.B 229 (.W 257 [3,5,11] (.W 283 [3,7] .L)) (.W 257 [3,5,11] (.W 283 [3,5,7,11] .L))) (.B 229 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.W 129 [3,7,11] (.W 211 [3,5] .L)))) _ _ _ (by decide +kernel) hs

theorem noB11476 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,53,31,23,11,5,7,17,67,83,331,661] [71,59,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,7,11] (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,7,11] (.W 211 [3,5] .L))) _ _ _ (by decide +kernel) hs

theorem noB11512 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,61,53,31,23,11,5,7,17,67,83,331,661] [89,71,59,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 137 (.B 191 (.B 211 (.W 257 [3,7,11] (.W 421 [3,7] .L)) (.W 257 [3,7,11] .L)) (.B 211 (.W 257 [3,7,11] .L) (.W 257 [3,7,11] .L))) (.B 191 (.B 211 (.W 257 [3,7,11] (.W 367 [3,5,7] .L)) (.W 257 [3,7,11] .L)) (.B 211 (.W 257 [3,7,11] .L) (.W 257 [3,7,11] .L))))) (.W 129 [3,5,7,11] (.B 137 (.W 191 [3,7] .L) (.B 191 (.W 211 [3,7] .L) (.W 211 [3,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB11604 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,53,31,23,11,5,7,17,67,83,331,661] [109,89,71,59,47,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 211 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 191 (.B 211 (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 367 [3,7,11] .L))) (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 211 (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 229 (.W 257 [3,11] .L) (.W 239 [3,11] .L))))) (.B 137 (.B 191 (.B 211 (.W 257 [3,5,11] (.W 421 [3,7,11] .L)) (.W 257 [3,5,11] .L)) (.B 211 (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.W 239 [3,5,11] .L))) (.B 179 (.W 211 [3,5,11] .L) (.B 191 (.B 211 (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 .L (.W 367 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.B 197 (.W 211 [3,11] .L) (.B 211 (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.B 229 (.W 257 [3,5,11] .L) (.W 239 [3,5,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB11622 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,31,23,11,5,7,17,67,83,331,661] [127,109,89,71,59,47,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 211 [3] .L) (.W 191 [3] .L)) (.B 137 (.W 191 [3,5] .L) (.B 179 (.W 211 [3,5] .L) (.B 191 (.W 211 [3,5] .L) (.W 197 [3,5,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB11623 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,31,23,11,5,7,17,67,83,331,661] [109,89,71,59,47,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB11604 C (incl hs hz (by decide))
  · exact noB11622 C (excl hs hz)

theorem noB11624 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,31,23,11,5,7,17,67,83,331,661] [89,71,59,47,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB11512 C (incl hs hz (by decide))
  · exact noB11623 C (excl hs hz)

theorem noB11625 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,31,23,11,5,7,17,67,83,331,661] [71,59,47,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB11476 C (incl hs hz (by decide))
  · exact noB11624 C (excl hs hz)

theorem noB11626 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,31,23,11,5,7,17,67,83,331,661] [59,47,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB11466 C (incl hs hz (by decide))
  · exact noB11625 C (excl hs hz)

theorem noB11627 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,31,23,11,5,7,17,67,83,331,661] [59,47,43,19,29,79] 33) : False := noB11626 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB11709 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,31,23,11,5,7,17,67,83,331,661] [61,59,47,43,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 109 (.B 127 (.W 129 [3,7] (.W 211 [3,7,11,13] .L)) (.W 129 [3,7] (.W 211 [3,7,13] .L))) (.B 127 (.W 129 [3,7] (.W 211 [3,5,11,13] .L)) (.W 129 [3,7] (.W 211 [3,5,13] .L)))) (.B 89 (.B 127 (.W 129 [3,7] (.W 211 [3,5,11,13] .L)) (.W 129 [3,7] (.W 211 [3,5,13] .L))) (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,11,13] .L) (.B 191 (.W 211 [3,5,7,11,13] .L) (.W 211 [3,5,7,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,13] .L) (.W 191 [3,5,7,11,13] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 211 [3,11,13] .L) (.B 191 (.W 211 [3,11,13] .L) (.W 211 [3,5,11,13] .L))) (.B 137 (.B 191 (.W 211 [3,5,11,13] .L) (.W 211 [3,5,11,13] .L)) (.B 179 (.W 211 [3,5,11,13] .L) (.B 191 (.W 211 [3,5,11,13] .L) (.B 197 (.W 211 [3,11,13] .L) (.W 211 [3,5,11,13] .L))))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 211 [3,13] .L) (.W 191 [3,5,13] .L)) (.B 137 (.W 191 [3,5,13] .L) (.W 179 [3,5,11,13] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB11710 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,31,23,11,5,7,17,67,83,331,661] [59,47,43,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB11627 C (incl hs hz (by decide))
  · exact noB11709 C (excl hs hz)

theorem noB11711 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,31,23,11,5,7,17,67,83,331,661] [47,43,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB11435 C (incl hs hz (by decide))
  · exact noB11710 C (excl hs hz)

theorem noB11788 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,59,31,23,11,5,7,17,67,83,331,661] [53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3,5,11] (.W 283 [3,7] .L)) (.B 191 (.W 257 [3,5,11] (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L))) (.W 257 [3,5,11] (.W 283 [3,5,7] .L)))) (.B 137 (.B 191 (.W 257 [3,5,11] (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L))) (.W 257 [3,5,11] (.B 263 (.W 283 [3,7] .L) (.W 283 [3,5,7] .L)))) (.B 191 (.W 257 [3,5,11] (.B 263 (.B 283 (.W 367 [3,7] .L) (.W 367 [3,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)))) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 (.W 283 [3,5,7] .L) (.W 283 [3,5,7] .L)))))))) (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3,5] .L) (.B 191 (.W 257 [3,5] .L) (.W 257 [3,5] .L))) (.B 137 (.B 191 (.W 257 [3,5] .L) (.W 257 [3,5] .L)) (.B 191 (.W 257 [3,5] .L) (.B 197 (.W 257 [3,5] .L) (.W 257 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB11810 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,59,31,23,11,5,7,17,67,83,331,661] [71,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 257 [3,5,11] .L) (.B 137 (.W 257 [3,5,11] .L) (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.W 129 [3,5,7,11] (.B 131 (.W 257 [3,5] .L) (.B 137 (.W 257 [3,5] .L) (.W 191 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB11892 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,31,23,11,5,7,17,67,83,331,661] [107,71,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 191 (.W 257 [3,5,11] (.W 353 [3,5,7] .L)) (.W 257 [3,5,11] .L)) (.B 191 (.W 257 [3,5,11] (.W 353 [3,5,7] .L)) (.W 257 [3,5,11] .L))) (.B 137 (.B 191 (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 .L (.W 353 [3,5,7] .L)))) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.B 191 (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.B 263 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L)))) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L)))))) (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 191 (.W 257 [3,5] .L) (.W 257 [3,5,11] .L)) (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.B 137 (.B 191 (.B 197 (.W 257 [3,5] .L) (.W 257 [3,5,11] .L)) (.B 197 (.W 257 [3,5] .L) (.W 257 [3,5,11] .L))) (.B 191 (.B 197 (.W 257 [3,5] .L) (.W 257 [3,5,11] .L)) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB11893 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,31,23,11,5,7,17,67,83,331,661] [71,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB11810 C (incl hs hz (by decide))
  · exact noB11892 C (excl hs hz)

theorem noB11894 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,31,23,11,5,7,17,67,83,331,661] [53,47,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB11788 C (incl hs hz (by decide))
  · exact noB11893 C (excl hs hz)

theorem noB11895 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,31,23,11,5,7,17,67,83,331,661] [53,47,43,19,29,79] 33) : False := noB11894 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB11932 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,59,31,23,11,5,7,17,67,83,331,661] [61,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,5,11,13] .L) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] .L) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,5,13] .L) (.W 191 [3,5,13] .L)) (.B 137 (.W 191 [3,5,13] .L) (.W 191 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB12004 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,31,23,11,5,7,17,67,83,331,661] [71,61,53,47,43,19,29,79] 65) : False := sound C (.B 107 (.B 127 (.W 129 [3,5,7] (.B 131 (.W 257 [3,5,11,13] .L) (.B 137 (.W 257 [3,5,11,13] .L) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))))) (.W 129 [3,5,7] (.B 131 (.W 257 [3,5,13] .L) (.B 137 (.W 257 [3,5,13] .L) (.W 191 [3,5,13] .L))))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 137 (.B 191 (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.B 191 (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 197 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] .L)))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)) (.B 137 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,7,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB12005 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,31,23,11,5,7,17,67,83,331,661] [61,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB11932 C (incl hs hz (by decide))
  · exact noB12004 C (excl hs hz)

theorem noB12006 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,31,23,11,5,7,17,67,83,331,661] [61,53,47,43,19,29,79] 33) : False := noB12005 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB12007 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,31,23,11,5,7,17,67,83,331,661] [53,47,43,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB11895 C (incl hs hz (by decide))
  · exact noB12006 C (excl hs hz)

theorem noB12029 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,61,31,23,11,5,7,17,67,83,331,661] [59,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 257 [3,11] .L) (.B 137 (.W 257 [3,5,11] .L) (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.W 129 [3,5,7,11] (.B 131 (.W 257 [3] .L) (.B 137 (.W 257 [3,5] .L) (.W 191 [3,5] .L))))) _ _ _ (by decide +kernel) hs

theorem noB12044 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,71,61,31,23,11,5,7,17,67,83,331,661] [89,59,53,47,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [7,11] (.W 257 [3,7,11] .L)) (.W 129 [7,11] (.W 257 [3,7] .L))) (.B 127 (.W 129 [3,7,11] (.W 229 [3,5,11] .L)) (.W 129 [3,7,11] (.W 229 [3,5] .L)))) _ _ _ (by decide +kernel) hs

theorem noB12071 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,71,61,31,23,11,5,7,17,67,83,331,661] [107,89,59,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3,7,11] (.W 283 [3,5,7] .L)) (.W 257 [3,7,11] .L)) (.B 191 (.W 257 [3,7,11] (.W 283 [3,5,7] .L)) (.W 257 [3,5,7,11] .L)))) (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3,7] .L) (.W 257 [3,7,11] .L)) (.B 191 (.W 257 [3,7,11] .L) (.W 257 [3,5,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB12153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,71,61,31,23,11,5,7,17,67,83,331,661] [109,107,89,59,53,47,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 191 (.W 257 [3,11] (.W 283 [3,7,11] .L)) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 179 (.W 257 [3,11] .L) (.B 191 (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.W 283 [3,5,7,11] .L)))) (.B 229 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))))) (.B 137 (.B 179 (.W 257 [3,5,11] .L) (.B 191 (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7,11] .L))) (.B 197 (.W 257 [3,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.B 179 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.B 197 (.W 229 [3,11] .L) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] (.W 263 [3,5,7,11] .L))))) (.B 197 (.W 229 [3,11] .L) (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB12195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,31,23,11,5,7,17,67,83,331,661] [127,109,107,89,59,53,47,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 191 (.W 257 [3] .L) (.W 239 [3] .L)) (.B 179 (.W 257 [3] .L) (.B 191 (.W 229 [3] .L) (.W 229 [3,11] .L)))) (.B 137 (.B 179 (.W 257 [3,5] .L) (.B 191 (.W 239 [3,5] .L) (.B 197 (.W 257 [3] .L) (.W 239 [3,5,11] .L)))) (.B 179 (.W 191 [3,5] .L) (.B 191 (.B 197 (.W 229 [3] .L) (.W 229 [3,5,11] .L)) (.B 197 (.W 229 [3] .L) (.W 229 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB12196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,31,23,11,5,7,17,67,83,331,661] [109,107,89,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB12153 C (incl hs hz (by decide))
  · exact noB12195 C (excl hs hz)

theorem noB12197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,31,23,11,5,7,17,67,83,331,661] [107,89,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB12071 C (incl hs hz (by decide))
  · exact noB12196 C (excl hs hz)

theorem noB12198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,31,23,11,5,7,17,67,83,331,661] [89,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB12044 C (incl hs hz (by decide))
  · exact noB12197 C (excl hs hz)

theorem noB12199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,31,23,11,5,7,17,67,83,331,661] [59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB12029 C (incl hs hz (by decide))
  · exact noB12198 C (excl hs hz)

theorem noB12253 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,61,31,23,11,5,7,17,67,83,331,661] [71,59,53,47,43,19,29,79] 65) : False := sound C (.B 107 (.B 127 (.W 129 [3,7,11] (.W 257 [3,5,11] .L)) (.W 129 [3,7,11] (.W 257 [3,5] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 137 (.B 191 (.W 257 [3,5,11] .L) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))) (.B 191 (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)))))) (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 191 [3] .L) (.W 191 [3,11] .L)) (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB12313 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,61,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,47,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3,7,11] .L) (.W 257 [3,7,11] .L)) (.B 191 (.W 257 [3,7,11] .L) (.W 257 [3,7,11] .L)))) (.W 129 [5,7,11] (.B 137 (.W 191 [3,7] .L) (.W 191 [3,7,11] .L)))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3,11] .L) (.B 191 (.W 229 [3,11] .L) (.W 229 [3,11] .L))) (.B 137 (.B 191 (.W 257 [3,5,11] .L) (.W 239 [3,5,11] .L)) (.B 179 (.W 257 [3,5,11] .L) (.B 191 (.W 229 [3,5,11] .L) (.B 197 (.W 229 [3,11] .L) (.W 229 [3,5,11] .L))))))) (.W 129 [3,5,7,11] (.B 131 (.B 137 (.W 257 [3] .L) (.W 191 [3] .L)) (.B 137 (.W 191 [3,5] .L) (.W 179 [3,5,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB12335 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [109,61,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [5,7,11] (.B 137 (.B 191 (.W 257 [3,5,7,11] .L) (.W 257 [3,5,7,11] .L)) (.B 191 (.W 257 [3,5,7,11] .L) (.W 257 [3,5,7,11] .L)))) (.W 129 [5,7,11] (.B 137 (.W 191 [3,5,7,11] .L) (.B 191 (.W 257 [3,5,7,11] .L) (.W 257 [3,5,7,11] .L))))) _ _ _ (by decide +kernel) hs

theorem noB12428 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [127,61,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,59,53,47,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 179 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 191 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.W 239 [3,5,11] .L))) (.B 179 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 191 (.B 229 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))) (.B 229 (.W 257 [3,5,7,11] .L) (.W 239 [3,5,7,11] .L))))) (.B 137 (.B 179 (.B 191 (.W 257 [3,5,11] .L) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))) (.B 191 (.B 197 (.W 239 [3,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.B 197 (.W 239 [3,11] .L) (.W 239 [3,5,7,11] .L)))) (.B 179 (.B 191 (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)) (.B 197 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))) (.B 191 (.B 197 (.W 229 [3,11] .L) (.B 229 (.W 257 [3,5,7,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L)))) (.B 197 (.W 229 [3,5,11] .L) (.B 229 (.W 257 [3,5,7,11] .L) (.W 239 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB12470 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [127,109,107,89,71,59,53,47,43,19,29,79] 65) : False := sound C (.W 129 [3,5,7,11] (.B 131 (.B 137 (.B 179 (.W 191 [3] .L) (.W 191 [3,5,11] .L)) (.B 179 (.W 191 [3,11] .L) (.B 191 (.W 229 [3,5,11] .L) (.W 229 [3,5,7,11] .L)))) (.B 137 (.B 179 (.W 191 [3,5,11] .L) (.B 191 (.B 197 (.W 239 [3] .L) (.W 239 [3,5,11] .L)) (.W 197 [3,5,7,11] .L))) (.B 179 (.W 191 [3,5,11] .L) (.B 191 (.B 197 (.W 229 [3,11] .L) (.W 229 [3,5,7,11] .L)) (.B 197 (.W 229 [3,5,11] .L) (.W 229 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB12471 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [109,107,89,71,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 127 ∈ P
  · exact noB12428 C (incl hs hz (by decide))
  · exact noB12470 C (excl hs hz)

theorem noB12472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [107,89,71,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 109 ∈ P
  · exact noB12335 C (incl hs hz (by decide))
  · exact noB12471 C (excl hs hz)

theorem noB12473 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [89,71,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB12313 C (incl hs hz (by decide))
  · exact noB12472 C (excl hs hz)

theorem noB12474 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [71,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB12253 C (incl hs hz (by decide))
  · exact noB12473 C (excl hs hz)

theorem noB12475 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB12199 C (incl hs hz (by decide))
  · exact noB12474 C (excl hs hz)

theorem noB12476 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,23,11,5,7,17,67,83,331,661] [59,53,47,43,19,29,79] 33) : False := noB12475 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB12495 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,71,31,23,11,5,7,17,67,83,331,661] [61,59,53,47,43,19,29,79] 65) : False := sound C (.B 127 (.W 129 [3,5,7] (.B 131 (.W 257 [3,11,13] .L) (.B 137 (.W 257 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.B 131 (.W 257 [3,13] .L) (.B 137 (.W 257 [3,5,13] .L) (.W 191 [3,5,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB12586 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,31,23,11,5,7,17,67,83,331,661] [89,61,59,53,47,43,19,29,79] 65) : False := sound C (.B 107 (.B 109 (.B 127 (.W 129 [3,7] (.W 257 [3,7,11,13] .L)) (.W 129 [3,7] (.W 257 [3,7,13] .L))) (.B 127 (.W 129 [3,7] (.W 229 [3,5,11,13] .L)) (.W 129 [3,7] (.W 229 [3,5,13] .L)))) (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)) (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,11,13] .L) (.W 191 [3,5,7,11,13] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.B 191 (.W 257 [3,11,13] .L) (.W 239 [3,5,11,13] .L)) (.B 179 (.W 257 [3,11,13] .L) (.B 191 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,11,13] .L)))) (.B 137 (.B 179 (.W 257 [3,5,11,13] .L) (.B 191 (.W 239 [3,5,11,13] .L) (.B 197 (.W 257 [3,11,13] .L) (.W 239 [3,5,11,13] .L)))) (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.B 197 (.W 229 [3,11,13] .L) (.W 229 [3,5,11,13] .L)) (.B 197 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,11,13] .L))))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 191 [3,5,13] .L) (.W 179 [3,5,11,13] .L)) (.B 137 (.W 179 [3,5,11,13] .L) (.W 179 [3,5,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB12587 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,31,23,11,5,7,17,67,83,331,661] [61,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB12495 C (incl hs hz (by decide))
  · exact noB12586 C (excl hs hz)

theorem noB12620 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [89,31,23,11,5,7,17,67,83,331,661] [71,61,59,53,47,43,19,29,79] 65) : False := sound C (.B 107 (.B 127 (.W 129 [3,7] (.W 257 [3,5,11,13] .L)) (.W 129 [3,7] (.W 257 [3,5,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)) (.B 137 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 191 [3,5,13] .L) (.W 191 [3,5,11,13] .L)) (.B 137 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs


theorem noB12662 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [107,31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,47,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,11,13] .L) (.W 191 [3,5,7,11,13] .L))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,13] .L) (.W 191 [3,5,7,11,13] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,11,13] .L) (.W 191 [3,5,11,13] .L)) (.B 137 (.W 191 [3,5,11,13] .L) (.B 179 (.W 257 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,13] .L) (.W 191 [3,5,13] .L)) (.B 137 (.W 191 [3,5,13] .L) (.W 179 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB12740 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [107,89,71,61,59,53,47,43,19,29,79] 65) : False := sound C (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)) (.B 191 (.W 257 [3,5,7,11,13] .L) (.W 257 [3,5,7,11,13] .L)))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,11,13] .L) (.W 191 [3,5,7,11,13] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L))) (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,7,11,13] .L)))) (.B 137 (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.B 197 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)) (.W 197 [3,5,7,11,13] .L))) (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.B 197 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,7,11,13] .L)) (.B 197 (.W 229 [3,5,11,13] .L) (.W 229 [3,5,7,11,13] .L))))))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 179 [3,5,11,13] .L) (.W 179 [3,5,7,11,13] .L)) (.B 137 (.W 179 [3,5,7,11,13] .L) (.W 179 [3,5,7,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB12741 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [89,71,61,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 107 ∈ P
  · exact noB12662 C (incl hs hz (by decide))
  · exact noB12740 C (excl hs hz)

theorem noB12742 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [71,61,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 89 ∈ P
  · exact noB12620 C (incl hs hz (by decide))
  · exact noB12741 C (excl hs hz)

theorem noB12743 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [61,59,53,47,43,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB12587 C (incl hs hz (by decide))
  · exact noB12742 C (excl hs hz)

theorem noB12744 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [61,59,53,47,43,19,29,79] 33) : False := noB12743 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB12745 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [59,53,47,43,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB12476 C (incl hs hz (by decide))
  · exact noB12744 C (excl hs hz)

theorem noB12746 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [53,47,43,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB12007 C (incl hs hz (by decide))
  · exact noB12745 C (excl hs hz)

theorem noB12747 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [47,43,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB11711 C (incl hs hz (by decide))
  · exact noB12746 C (excl hs hz)

theorem noB12748 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [43,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB11348 C (incl hs hz (by decide))
  · exact noB12747 C (excl hs hz)

theorem noB12749 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [19,29,79] 33) : False := by
  by_cases hz : 43 ∈ P
  · exact noB9135 C (incl hs hz (by decide))
  · exact noB12748 C (excl hs hz)

theorem noB12750 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,11,5,7,17,67,83,331,661] [19,29,79] 17) : False := noB12749 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB12782 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,23,11,5,7,17,67,83,331,661] [31,19,29,79] 33) : False := sound C (.B 59 (.W 65 [3] (.B 127 (.W 129 [3,5,7] (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,5,7] (.W 211 [3,5,11] .L)))) (.W 65 [3] (.B 127 (.W 129 [3,5,7] (.B 137 (.W 211 [3,11] .L) (.B 191 (.B 211 (.W 229 [3,11] .L) (.W 229 [3,11] .L)) (.W 211 [3,11] .L)))) (.W 129 [3,5,7] (.B 137 (.W 211 [3,11] .L) (.W 191 [3,11] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB12827 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,23,11,5,7,17,67,83,331,661] [53,31,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,11] .L) (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,7] (.W 257 [3,5,11] .L)) (.W 129 [3,5,7] (.W 257 [3,5,11] .L))) (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB12912 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,23,11,5,7,17,67,83,331,661] [59,53,31,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.B 127 (.W 129 [3,5,7] (.W 257 [3,11] .L)) (.W 129 [3,5,7] (.W 257 [3,11] .L))) (.B 127 (.W 129 [3,5,7] (.B 137 (.B 191 (.W 257 [3,11] .L) (.W 239 [3,11] .L)) (.B 179 (.W 257 [3,11] .L) (.B 191 (.W 229 [3,11] .L) (.W 229 [3,11] .L))))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,11] .L) (.W 179 [3,11] .L))))) (.B 89 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,11] .L) (.W 191 [3,11] .L))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,11] .L) (.W 191 [3,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,11] .L) (.W 191 [3,11] .L))) (.W 129 [3,5,7] (.B 137 (.W 257 [3,11] .L) (.W 191 [3,11] .L)))) (.B 127 (.W 129 [3,5,7] (.B 137 (.B 179 (.W 191 [3,11] .L) (.B 191 (.W 239 [3,11] .L) (.W 239 [3,5,11] .L))) (.B 179 (.W 191 [3,11] .L) (.B 191 (.W 229 [3,5,11] .L) (.W 229 [3,5,7,11] .L))))) (.W 129 [3,5,7] (.B 137 (.W 179 [3,5,11] .L) (.W 179 [3,5,7,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB12913 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,23,11,5,7,17,67,83,331,661] [53,31,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB12827 C (incl hs hz (by decide))
  · exact noB12912 C (excl hs hz)

theorem noB12914 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,23,11,5,7,17,67,83,331,661] [31,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB12782 C (incl hs hz (by decide))
  · exact noB12913 C (excl hs hz)

theorem noB12950 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,23,11,5,7,17,67,83,331,661] [47,31,19,29,79] 33) : False := sound C (.B 59 (.W 65 [3] (.B 127 (.W 129 [3,5,7] (.B 137 (.W 211 [3,5,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,7] (.B 137 .L (.W 191 [3,5] .L))))) (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,7] (.W 211 [3,11] .L)) (.W 129 [3,5,7] (.W 211 [3] .L))) (.B 89 (.W 127 [3,5,7] .L) (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,11] .L) (.W 179 [3,11] .L))) (.W 129 [3,5,7] (.W 137 [3,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13039 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,23,11,5,7,17,67,83,331,661] [53,47,31,19,29,79] 33) : False := sound C (.B 59 (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5] .L) (.W 191 [3,5,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 257 [3,5,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,7] .L)) (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,7,11] .L))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,7,11] .L))))))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [5,7] .L) (.B 107 (.W 127 [5,7] .L) (.B 127 (.W 129 [5,7] (.B 137 (.W 179 [3,11] .L) (.W 179 [3,5,11] .L))) (.W 129 [5,7] (.B 137 (.W 179 [3,11] .L) (.W 179 [3,5,11] .L)))))) (.B 89 (.B 107 (.W 127 [5,7] .L) (.B 127 (.W 129 [5,7] (.B 137 (.W 191 [3,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [5,7] .L))) (.B 107 (.W 127 [5,7] .L) (.B 127 (.W 129 [5,7] (.B 137 (.W 179 [3,5,7,11] .L) (.W 179 [3,5,7,11] .L))) (.W 129 [5,7] (.B 137 (.W 179 [3,5,7,11] .L) (.W 179 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB13040 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,23,11,5,7,17,67,83,331,661] [47,31,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB12950 C (incl hs hz (by decide))
  · exact noB13039 C (excl hs hz)

theorem noB13041 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,23,11,5,7,17,67,83,331,661] [31,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB12914 C (incl hs hz (by decide))
  · exact noB13040 C (excl hs hz)

theorem noB13076 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,23,11,5,7,17,67,83,331,661] [43,31,19,29,79] 33) : False := sound C (.B 59 (.W 65 [3] (.B 127 (.W 129 [3,7] (.W 211 [3,5,11] .L)) (.W 129 [3,7] (.W 211 [3,5,11] .L)))) (.W 65 [3] (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 211 [3,7,11] .L) (.W 191 [3,7,11] .L))) (.W 129 [3,5,7] .L)) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 211 [3,11] .L) (.B 137 (.W 211 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.W 129 [3,5,7] (.B 131 .L (.W 137 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,23,11,5,7,17,67,83,331,661] [53,43,31,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,7] (.B 131 (.W 257 [3,5,11] .L) (.B 137 (.W 257 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.W 129 [3,5,7] (.B 131 (.W 257 [3,5,11] .L) (.B 137 (.W 257 [3,5,11] .L) (.W 191 [3,5,11] .L))))) (.B 107 (.W 127 [3,7] .L) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L)) (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L)) (.B 137 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB13216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,23,11,5,7,17,67,83,331,661] [59,53,43,31,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,7] .L) (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,7,11] .L) (.W 191 [3,7,11] .L))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,7,11] .L) (.W 191 [3,7,11] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 257 [3,11] .L) (.W 191 [3,11] .L)) (.B 137 (.W 191 [3,5,11] .L) (.W 179 [3,5,11] .L)))) (.W 129 [3,5,7] (.B 131 (.B 137 .L (.W 191 [3,11] .L)) (.B 137 (.W 191 [3,5,11] .L) (.W 179 [3,5,11] .L))))))) (.B 89 (.W 127 [3,5,7] .L) (.B 107 (.B 109 (.W 127 [3,5,7] .L) (.W 127 [3,5,7] .L)) (.B 109 (.B 127 (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,11] .L) (.W 191 [3,5,7,11] .L))) (.W 129 [3,5,7] (.B 137 (.W 191 [3,5,7,11] .L) (.W 191 [3,5,7,11] .L)))) (.B 127 (.W 129 [3,5,7] (.B 131 (.B 137 (.W 179 [3,11] .L) (.W 179 [3,5,11] .L)) (.B 137 (.W 179 [3,5,11] .L) (.W 179 [3,5,7,11] .L)))) (.W 129 [3,5,7] (.B 131 (.B 137 (.W 179 [3,11] .L) (.W 179 [3,5,11] .L)) (.B 137 (.W 179 [3,5,11] .L) (.W 179 [3,5,7,11] .L)))))))))) _ _ _ (by decide +kernel) hs

theorem noB13217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,23,11,5,7,17,67,83,331,661] [53,43,31,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB13125 C (incl hs hz (by decide))
  · exact noB13216 C (excl hs hz)

theorem noB13218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,23,11,5,7,17,67,83,331,661] [43,31,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB13076 C (incl hs hz (by decide))
  · exact noB13217 C (excl hs hz)

theorem noB13275 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,11,5,7,17,67,83,331,661] [47,43,31,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.W 65 [3] (.W 127 [3,5,7] .L)) (.W 65 [3,5] (.B 71 (.B 109 (.W 127 [3,7] .L) (.W 127 [3,7] .L)) (.B 89 (.W 127 [3,7] .L) (.B 109 (.W 127 [3,5,7] .L) (.W 127 [3,5,7] .L)))))) (.B 59 (.W 65 [3,5] (.B 71 (.W 127 [3,5,7] .L) (.B 107 (.W 127 [3,5,7] .L) (.W 127 [3,5,7] .L)))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5,7] .L) (.B 107 (.W 109 [3,7] .L) (.B 109 (.W 127 [5,7] .L) (.W 127 [3,5,7] .L)))) (.B 89 (.B 107 (.W 127 [3,7] .L) (.W 127 [3,5,7] .L)) (.B 107 (.W 109 [3,5,7] .L) (.B 109 (.W 127 [5,7] .L) (.W 127 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB13276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,11,5,7,17,67,83,331,661] [43,31,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB13218 C (incl hs hz (by decide))
  · exact noB13275 C (excl hs hz)

theorem noB13277 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,11,5,7,17,67,83,331,661] [31,19,29,79] 33) : False := by
  by_cases hz : 43 ∈ P
  · exact noB13041 C (incl hs hz (by decide))
  · exact noB13276 C (excl hs hz)

theorem noB13278 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,11,5,7,17,67,83,331,661] [31,19,29,79] 17) : False := noB13277 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB13279 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,11,5,7,17,67,83,331,661] [19,29,79] 17) : False := by
  by_cases hz : 31 ∈ P
  · exact noB12750 C (incl hs hz (by decide))
  · exact noB13278 C (excl hs hz)

theorem noB13335 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,47,43,31,11,5,7,17,67,83,331,661] [23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3] (.B 127 (.W 129 [3,5,11] (.B 191 (.B 211 (.W 257 [3,5,11] (.W 421 [3,7] .L)) (.W 257 [3,5,11] (.W 487 [3,7] .L))) (.B 211 (.W 257 [3,5,11] (.B 257 (.W 421 [3,7] .L) (.B 281 (.W 421 [3,7] .L) (.W 353 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 257 .L (.W 281 [3,5,7] .L)))))) (.W 129 [3,5,11] (.B 191 (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))))) (.W 65 [3] (.B 127 (.W 129 [3,5] (.B 191 (.B 211 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 211 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))) (.W 129 [3,5] (.W 191 [3,5,11,13] .L))))) _ _ _ (by decide +kernel) hs

theorem noB13402 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,53,47,43,31,11,5,7,17,67,83,331,661] [59,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,11] (.B 211 (.W 257 [3,11] (.W 283 [3,7,11] .L)) (.W 257 [3,11] (.W 283 [3,7,11] .L)))) (.W 129 [3,5,11] (.W 211 [3,11] .L))) (.B 89 (.B 127 (.W 129 [3,5,11] (.B 211 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.W 129 [3,5,11] (.W 211 [3,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 179 (.W 211 [3,11] .L) (.B 191 (.B 211 (.B 239 (.W 257 [3,11] (.W 421 [3,7] .L)) (.W 257 [3,11] (.B 257 (.W 421 [3,7,11] .L) (.W 281 [3,5,7,11] .L)))) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 211 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))))) (.W 129 [3,5,7,11] (.B 179 (.W 211 [3,11] .L) (.B 191 (.W 211 [3,11] .L) (.W 211 [3,11] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB13435 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,11,5,7,17,67,83,331,661] [61,59,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5] (.W 211 [3,11,13] .L)) (.W 129 [3,5] (.W 211 [3,11,13] .L))) (.B 89 (.B 127 (.W 129 [3,5] (.W 211 [3,11,13] .L)) (.W 129 [3,5] (.W 211 [3,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 179 (.W 211 [3,11,13] .L) (.B 191 (.B 211 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)) (.W 211 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB13436 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,11,5,7,17,67,83,331,661] [59,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB13402 C (incl hs hz (by decide))
  · exact noB13435 C (excl hs hz)

theorem noB13437 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,43,31,11,5,7,17,67,83,331,661] [23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB13335 C (incl hs hz (by decide))
  · exact noB13436 C (excl hs hz)

theorem noB13509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,43,31,11,5,7,17,67,83,331,661] [53,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] (.B 257 (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 281 (.B 283 (.W 487 [3,7] .L) (.W 487 [3,7] .L)) (.B 283 (.W 353 [3,5,7] .L) (.W 353 [3,5,7] .L))))) (.W 257 [3,5,11] (.B 257 (.W 281 [3,5,7] .L) (.B 281 (.W 283 [3,5,7] .L) (.W 283 [3,5,7] .L)))))) (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] (.B 257 (.W 281 [3,5,7] .L) (.W 281 [3,5,7] .L))) (.W 257 [3,5,7,11] (.B 257 .L (.W 281 [3,5,7,17] .L))))) (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13542 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,11,5,7,17,67,83,331,661] [61,53,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5] (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3,5] (.W 191 [3,5,11,13] .L))) (.B 107 (.B 127 (.W 129 [3,5] (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3,5] (.W 191 [3,5,11,13] .L))) (.B 127 (.W 129 [3,5] (.B 191 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,7,11,13] .L))) (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB13543 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,43,31,11,5,7,17,67,83,331,661] [53,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB13509 C (incl hs hz (by decide))
  · exact noB13542 C (excl hs hz)

theorem noB13593 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,43,31,11,5,7,17,67,83,331,661] [59,53,23,19,29,79] 65) : False := sound C (.B 89 (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.W 129 [3,5,11] (.W 191 [3,11] .L))) (.B 107 (.B 127 (.W 129 [3,5,11] (.W 257 [3,11] .L)) (.W 129 [3,5,11] (.W 257 [3,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 179 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 191 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11] (.B 257 .L (.W 281 [3,5,7,11] .L)))) (.B 239 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))))) (.W 129 [3,5,7,11] (.B 179 (.W 191 [3,11] .L) (.B 191 (.W 239 [3,11] .L) (.W 239 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13654 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,11,5,7,17,67,83,331,661] [71,59,53,23,19,29,79] 65) : False := sound C (.B 89 (.B 107 (.B 127 (.W 129 [3,5,11] (.W 257 [3,11] .L)) (.W 129 [3,5,11] (.W 257 [3,11] .L))) (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,5,11] (.W 191 [3,5,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,7,11] (.B 179 (.W 257 [3,11] .L) (.B 191 (.W 239 [3,11] .L) (.W 239 [3,11] .L)))) (.W 129 [3,5,7,11] (.B 179 (.W 257 [3,11] .L) (.W 191 [3,11] .L)))) (.B 127 (.W 129 [3,5,7,11] (.B 179 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L)) (.W 239 [3,5,7,11] .L)))) (.W 129 [3,5,7,11] (.B 179 (.W 191 [3,5,11] .L) (.B 191 (.W 239 [3,5,7,11] .L) (.W 239 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13655 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,11,5,7,17,67,83,331,661] [59,53,23,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB13593 C (incl hs hz (by decide))
  · exact noB13654 C (excl hs hz)

theorem noB13656 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,43,31,11,5,7,17,67,83,331,661] [59,53,23,19,29,79] 33) : False := noB13655 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB13730 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,11,5,7,17,67,83,331,661] [61,59,53,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.B 127 (.W 129 [3,5] (.B 191 (.W 257 [3,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3,5] (.W 191 [3,5,11,13] .L))) (.B 107 (.B 127 (.W 129 [3,5] (.W 257 [3,11,13] .L)) (.W 129 [3,5] (.W 257 [3,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 239 [3,5,11,13] .L) (.W 239 [3,5,11,13] .L)))) (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L))))) (.B 89 (.B 107 (.B 127 (.W 129 [3,5] (.W 257 [3,11,13] .L)) (.W 129 [3,5] (.W 257 [3,11,13] .L))) (.B 127 (.W 129 [3,5] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,11,13] .L)))) (.B 107 (.B 127 (.W 129 [3,5,7] (.B 179 (.W 257 [3,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 179 (.W 191 [3,5,11,13] .L) (.B 191 (.W 239 [3,5,7,11,13] .L) (.W 239 [3,5,7,11,13] .L)))) (.W 129 [3,5,7] (.W 179 [3,5,7,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13731 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,11,5,7,17,67,83,331,661] [59,53,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB13656 C (incl hs hz (by decide))
  · exact noB13730 C (excl hs hz)

theorem noB13732 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,11,5,7,17,67,83,331,661] [53,23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB13543 C (incl hs hz (by decide))
  · exact noB13731 C (excl hs hz)

theorem noB13733 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,31,11,5,7,17,67,83,331,661] [23,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB13437 C (incl hs hz (by decide))
  · exact noB13732 C (excl hs hz)

theorem noB13775 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,43,31,11,5,7,17,67,83,331,661] [47,23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,11] (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,5,11] (.W 211 [3,5] .L))) (.B 127 (.W 129 [3,5,11] (.B 191 (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.W 211 [3,5,11] .L))) (.W 129 [3,5,11] (.W 191 [3,5,11] .L))))) (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5] (.W 211 [3,5,11,13] .L)) (.W 129 [3,5] (.W 211 [3,5,13] .L))) (.B 127 (.W 129 [3,5] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB13842 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,11,5,7,17,67,83,331,661] [59,47,23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,7,11] (.B 191 (.B 211 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.W 211 [3,11] .L))) (.W 129 [3,5,7,11] (.W 191 [3] .L))) (.B 89 (.B 127 (.W 129 [3,5,11] (.W 191 [3,11] .L)) (.W 129 [3,5,11] (.W 191 [3] .L))) (.B 107 (.B 127 (.W 129 [3,5,11] (.W 211 [3,11] .L)) (.W 129 [3,5,11] (.W 211 [3] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 179 (.W 191 [3,11] .L) (.B 191 (.W 211 [3,11] .L) (.W 211 [3,5,11] .L)))) (.W 129 [3,5,7,11] (.W 179 [3,5,11] .L))))))) (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,7] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5,7] (.W 191 [3,5,13] .L))) (.B 89 (.W 127 [3,5] .L) (.B 107 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L)) (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB13843 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,43,31,11,5,7,17,67,83,331,661] [47,23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB13775 C (incl hs hz (by decide))
  · exact noB13842 C (excl hs hz)

theorem noB13914 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,43,31,11,5,7,17,67,83,331,661] [53,47,23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3,5] (.B 71 (.B 107 (.B 127 (.W 129 [3,5,11] (.W 257 [3,5,11] .L)) (.W 129 [3,5,11] (.W 257 [3,5] .L))) (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,5,11] (.W 191 [3,5,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,11] (.W 191 [3,5,11] .L)) (.W 129 [3,5,11] (.W 191 [3,5,11] .L))) (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,5,7,11] .L) (.W 257 [3,5,7,11] .L))) (.W 129 [3,5,11] (.W 191 [3,5,7,11] .L)))))) (.W 65 [3,5] (.B 71 (.B 107 (.B 127 (.W 129 [3,5] (.W 257 [3,5,11,13] .L)) (.W 129 [3,5] (.W 257 [3,5,13] .L))) (.B 127 (.W 129 [3,5] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,11,13] .L)))) (.B 107 (.B 127 (.W 129 [3,5] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,11,13] .L))) (.B 127 (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB13981 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,43,31,11,5,7,17,67,83,331,661] [59,53,47,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.B 127 (.W 129 [5,11] (.W 191 [3,11] .L)) (.W 129 [5,11] (.W 191 [3,11] .L))) (.B 107 (.B 127 (.W 129 [5,7,11] (.W 191 [3,11] .L)) (.W 129 [5,7,11] (.W 191 [3] .L))) (.B 127 (.W 129 [5,7,11] (.B 179 (.W 191 [3,11] .L) (.B 191 (.W 239 [3,5,11] .L) (.W 239 [3,5,7,11] .L)))) (.W 129 [5,7,11] (.W 179 [3,5,7,11] .L))))) (.B 89 (.B 107 (.B 127 (.W 129 [5,11] (.W 191 [3,11] .L)) (.W 129 [5,11] .L)) (.B 127 (.W 129 [5,11] (.W 191 [3,5,7,11] .L)) (.W 129 [5,11] (.W 191 [3,5,7,11] .L)))) (.B 107 (.B 127 (.W 129 [5,7,11] (.W 179 [3,5,11] .L)) (.W 129 [5,7,11] (.W 179 [3,5,11] .L))) (.B 127 (.W 129 [5,7,11] (.B 179 (.W 191 [3,5,7,11] .L) (.B 191 (.W 239 [3,5,7,11] .L) (.W 239 [3,5,7,11] .L)))) (.W 129 [5,7,11] (.W 179 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14032 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,11,5,7,17,67,83,331,661] [61,59,53,47,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.B 127 (.W 129 [3,5] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,11,13] .L))) (.B 107 (.B 127 (.W 129 [3,5,7] (.W 191 [3,5,11,13] .L)) (.W 129 [3,5,7] (.W 191 [3,5,13] .L))) (.B 127 (.W 129 [3,5,7] (.W 179 [3,5,7,11,13] .L)) (.W 129 [3,5,7] (.W 179 [3,5,7,11,13] .L))))) (.B 89 (.B 107 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)))) (.B 107 (.B 127 (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L)) (.W 129 [3,5,7] (.W 179 [3,5,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.W 179 [3,5,7,11,13] .L)) (.W 129 [3,5,7] (.W 179 [3,5,7,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14033 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,11,5,7,17,67,83,331,661] [59,53,47,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB13981 C (incl hs hz (by decide))
  · exact noB14032 C (excl hs hz)

theorem noB14034 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,11,5,7,17,67,83,331,661] [53,47,23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB13914 C (incl hs hz (by decide))
  · exact noB14033 C (excl hs hz)

theorem noB14035 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,11,5,7,17,67,83,331,661] [47,23,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB13843 C (incl hs hz (by decide))
  · exact noB14034 C (excl hs hz)

theorem noB14036 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,31,11,5,7,17,67,83,331,661] [23,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB13733 C (incl hs hz (by decide))
  · exact noB14035 C (excl hs hz)

theorem noB14071 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,53,47,31,11,5,7,17,67,83,331,661] [43,23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3] (.B 127 (.W 129 [3,5,11] (.B 131 (.W 211 [3,5,11] .L) (.B 191 (.B 211 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.W 211 [3,5,11] .L)))) (.W 129 [3,5,11] (.B 131 (.W 211 [3,5,11] .L) (.W 191 [3,5,11] .L))))) (.W 65 [3] (.B 127 (.W 129 [3,5] (.B 131 (.W 211 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5] (.B 131 (.W 211 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB14162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,11,5,7,17,67,83,331,661] [59,43,23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3,5] (.B 71 (.B 109 (.B 127 (.W 129 [3,11] (.W 211 [3,7,11] .L)) (.W 129 [3,11] (.W 211 [3,7,11] .L))) (.B 127 (.W 129 [3,11] (.W 211 [3,5,11] .L)) (.W 129 [3,11] (.W 211 [3,5,11] .L)))) (.B 89 (.B 127 (.W 129 [3,11] (.W 211 [3,5,11] .L)) (.W 129 [3,11] (.W 211 [3,5,11] .L))) (.B 109 (.B 127 (.W 129 [3,5,11] (.W 191 [3,7,11] .L)) (.W 129 [3,5,11] (.W 191 [3,7,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 191 [3,11] .L) (.B 179 (.W 211 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.W 129 [3,5,7,11] (.B 131 (.W 191 [3,11] .L) (.W 179 [3,5,11] .L)))))))) (.W 65 [3,5] (.B 71 (.B 109 (.B 127 (.W 129 [3] (.W 211 [3,7,11,13] .L)) (.W 129 [3] (.W 211 [3,7,11,13] .L))) (.B 127 (.W 129 [3] (.W 211 [3,5,11,13] .L)) (.W 129 [3] (.W 211 [3,5,11,13] .L)))) (.B 89 (.W 127 [3] .L) (.B 109 (.B 127 (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 191 [3,5,11,13] .L) (.W 179 [3,5,11,13] .L))) (.W 129 [3,5,7] (.B 131 (.W 191 [3,5,11,13] .L) (.W 179 [3,5,11,13] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB14163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,47,31,11,5,7,17,67,83,331,661] [43,23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB14071 C (incl hs hz (by decide))
  · exact noB14162 C (excl hs hz)


theorem noB14226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,59,47,31,11,5,7,17,67,83,331,661] [53,43,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5,11] (.B 131 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.W 257 [3,5,11] .L) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.B 107 (.B 127 (.W 129 [3,5,11] (.B 131 (.W 257 [3,5,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,11] (.B 131 (.W 257 [3,5,11] .L) (.W 191 [3,5,11] .L)))) (.B 127 (.W 129 [3,5,11] (.B 131 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 191 (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 197 (.W 257 [3,5,11] .L) (.W 257 [3,5,7,11] .L))))) (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,11] .L) (.W 191 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14265 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,11,5,7,17,67,83,331,661] [61,53,43,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,5] (.B 131 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5] (.B 131 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L)))) (.B 107 (.B 127 (.W 129 [3,5] (.B 131 (.W 257 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5] (.W 131 [3,5,11,13] .L))) (.B 127 (.W 129 [3,5] (.B 131 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,7,11,13] .L))) (.W 129 [3,5] (.B 131 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,7,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14266 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,47,31,11,5,7,17,67,83,331,661] [53,43,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB14226 C (incl hs hz (by decide))
  · exact noB14265 C (excl hs hz)

theorem noB14338 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [71,61,47,31,11,5,7,17,67,83,331,661] [59,53,43,23,19,29,79] 65) : False := sound C (.B 89 (.B 127 (.W 129 [3,5,11] (.B 131 (.W 257 [3,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,11] (.B 131 (.W 257 [3,11] .L) (.W 191 [3,5,11] .L)))) (.B 107 (.B 109 (.B 127 (.W 129 [3,11] (.W 257 [3,7,11] .L)) (.W 129 [3,11] (.W 257 [3,7,11] .L))) (.B 127 (.W 129 [3,11] (.W 257 [3,5,11] .L)) (.W 129 [3,11] (.W 257 [3,5,11] .L)))) (.B 109 (.B 127 (.W 129 [3,5,11] (.B 191 (.W 257 [3,7,11] .L) (.W 257 [3,5,7,11] .L))) (.W 129 [3,5,11] (.W 191 [3,5,7,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 179 (.W 257 [3,11] .L) (.B 191 (.W 239 [3,11] .L) (.W 239 [3,11] .L))) (.B 179 (.W 191 [3,5,11] .L) (.B 191 (.B 197 (.W 257 [3,11] .L) (.W 239 [3,5,11] .L)) (.B 197 (.W 239 [3,11] .L) (.W 239 [3,5,11] .L)))))) (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,11] .L) (.W 179 [3,5,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14410 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,11,5,7,17,67,83,331,661] [71,59,53,43,23,19,29,79] 65) : False := sound C (.B 89 (.B 107 (.W 127 [3,11] .L) (.B 127 (.W 129 [3,5,11] (.B 131 (.W 191 [3,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,11] (.B 131 (.W 191 [3,11] .L) (.W 191 [3,5,11] .L))))) (.B 107 (.B 109 (.B 127 (.W 129 [3,5,11] (.W 191 [3,7,11] .L)) (.W 129 [3,5,11] (.W 191 [3,7,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 191 [3,11] .L) (.W 179 [3,5,11] .L))) (.W 129 [3,5,7,11] (.B 131 (.W 191 [3,11] .L) (.W 179 [3,5,11] .L))))) (.B 109 (.B 127 (.W 129 [3,5,11] (.W 191 [3,5,7,11] .L)) (.W 129 [3,5,11] (.W 191 [3,5,7,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.B 179 (.W 191 [3,11] .L) (.W 191 [3,5,7,11] .L)) (.B 179 (.W 191 [3,5,11] .L) (.B 191 (.B 197 (.W 239 [3,11] .L) (.W 239 [3,5,7,11] .L)) (.W 197 [3,5,7,11] .L))))) (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,5,7,11] .L) (.W 179 [3,5,7,11] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,11,5,7,17,67,83,331,661] [59,53,43,23,19,29,79] 65) : False := by
  by_cases hz : 71 ∈ P
  · exact noB14338 C (incl hs hz (by decide))
  · exact noB14410 C (excl hs hz)

theorem noB14412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,47,31,11,5,7,17,67,83,331,661] [59,53,43,23,19,29,79] 33) : False := noB14411 C (extend (F := [3,5]) C hs (by decide +kernel))

theorem noB14505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,11,5,7,17,67,83,331,661] [61,59,53,43,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.B 127 (.W 129 [3,5] (.B 131 (.W 257 [3,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5] (.W 131 [3,5,11,13] .L))) (.B 107 (.B 109 (.W 127 [3] .L) (.B 127 (.W 129 [3] (.W 257 [3,5,11,13] .L)) (.W 129 [3] .L))) (.B 109 (.B 127 (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 179 [3,5,11,13] .L) (.W 179 [3,5,11,13] .L))) (.W 129 [3,5,7] (.B 131 (.W 179 [3,5,11,13] .L) (.W 179 [3,5,11,13] .L))))))) (.B 89 (.B 107 (.W 127 [3] .L) (.B 127 (.W 129 [3,5] (.B 131 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5] (.W 131 [3,5,11,13] .L)))) (.B 107 (.B 109 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 191 [3,5,11,13] .L) (.W 179 [3,5,11,13] .L))) (.W 129 [3,5,7] (.W 131 [3,5,11,13] .L)))) (.B 109 (.B 127 (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L)) (.W 129 [3,5] (.W 191 [3,5,7,11,13] .L))) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 179 [3,5,7,11,13] .L) (.W 179 [3,5,7,11,13] .L))) (.W 129 [3,5,7] (.B 131 (.W 179 [3,5,7,11,13] .L) (.W 179 [3,5,7,11,13] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB14506 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,11,5,7,17,67,83,331,661] [59,53,43,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB14412 C (incl hs hz (by decide))
  · exact noB14505 C (excl hs hz)

theorem noB14507 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,11,5,7,17,67,83,331,661] [53,43,23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB14266 C (incl hs hz (by decide))
  · exact noB14506 C (excl hs hz)

theorem noB14508 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,11,5,7,17,67,83,331,661] [43,23,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB14163 C (incl hs hz (by decide))
  · exact noB14507 C (excl hs hz)

theorem noB14601 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [53,31,11,5,7,17,67,83,331,661] [47,43,23,19,29,79] 33) : False := sound C (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.B 127 (.W 129 [3,11] (.W 211 [3,5,11] .L)) (.W 129 [3,11] (.W 211 [3,5] .L))) (.B 127 (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,11] (.B 131 .L (.W 191 [3,5,11] .L)))))) (.W 65 [3,5] (.B 71 (.W 127 [3] .L) (.W 127 [3,5] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.B 109 (.W 127 [3,5,11] .L) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 211 [3,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,7,11] (.B 131 .L (.W 191 [3,5] .L))))) (.B 89 (.W 127 [3,5,11] .L) (.B 107 (.B 109 (.W 127 [3,11] .L) (.W 127 [3,11] .L)) (.B 109 (.B 127 (.W 129 [3,5,11] (.W 191 [3,5,7,11] .L)) (.W 129 [3,5,11] .L)) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,11] .L) (.W 179 [3,5,11] .L))) (.W 129 [3,5,7,11] (.B 131 .L (.W 179 [3,5,11] .L))))))))) (.W 65 [3,5] (.B 71 (.B 109 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L)) (.B 89 (.W 127 [3,5] .L) (.B 107 (.W 109 [3] .L) (.B 109 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB14664 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [59,31,11,5,7,17,67,83,331,661] [53,47,43,23,19,29,79] 33) : False := sound C (.B 61 (.W 65 [3,5] (.B 71 (.B 107 (.W 127 [3,11] .L) (.B 127 (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L))) (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,11] .L) (.W 191 [3,5,11] .L))))) (.B 107 (.W 127 [3,5,11] .L) (.B 127 (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,7,11] .L) (.W 191 [3,5,7,11] .L))) (.W 129 [3,5,11] (.B 131 (.W 191 [3,5,7,11] .L) (.W 191 [3,5,7,11] .L))))))) (.W 65 [3,5] (.B 71 (.B 107 (.W 127 [3] .L) (.B 127 (.W 129 [3,5] (.B 131 (.W 191 [3,5,11,13] .L) (.W 191 [3,5,11,13] .L))) (.W 129 [3,5] (.W 131 [3,5,11,13] .L)))) (.B 107 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5] (.B 131 (.W 191 [3,5,7,11,13] .L) (.W 191 [3,5,7,11,13] .L))) (.W 129 [3,5] (.W 131 [3,5,7,11,13] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14729 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [61,31,11,5,7,17,67,83,331,661] [59,53,47,43,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5,11] .L) (.B 107 (.B 109 (.W 127 [5,11] .L) (.W 127 [3,5,7,11] .L)) (.B 109 (.B 127 (.W 129 [5,11] (.W 191 [3,5,7,11] .L)) (.W 129 [5,11] (.W 191 [3,5,7,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,5,11] .L) (.W 179 [3,5,7,11] .L))) (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,5,11] .L) (.W 179 [3,5,7,11] .L))))))) (.B 89 (.B 107 (.W 127 [3,5,11] .L) (.W 127 [3,5,11] .L)) (.B 107 (.B 109 (.W 127 [5,11] .L) (.W 127 [3,5,7,11] .L)) (.B 109 (.B 127 (.W 129 [5,11] (.W 191 [3,5,7,11] .L)) (.W 129 [5,11] (.W 191 [3,5,7,11] .L))) (.B 127 (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,5,7,11] .L) (.W 179 [3,5,7,11] .L))) (.W 129 [3,5,7,11] (.B 131 (.W 179 [3,5,7,11] .L) (.W 179 [3,5,7,11] .L))))))))) _ _ _ (by decide +kernel) hs

theorem noB14777 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [61,59,53,47,43,23,19,29,79] 33) : False := sound C (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5] .L) (.B 107 (.B 109 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L)) (.B 109 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 179 [3,5,11,13] .L) (.W 179 [3,5,7,11,13] .L))) (.W 129 [3,5,7] .L))))) (.B 89 (.B 107 (.W 127 [3,5] .L) (.W 127 [3,5] .L)) (.B 107 (.B 109 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L)) (.B 109 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5,7] (.B 131 (.W 179 [3,5,7,11,13] .L) (.W 179 [3,5,7,11,13] .L))) (.W 129 [3,5,7] (.W 131 [3,5,7,11,13] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB14778 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [59,53,47,43,23,19,29,79] 33) : False := by
  by_cases hz : 61 ∈ P
  · exact noB14729 C (incl hs hz (by decide))
  · exact noB14777 C (excl hs hz)

theorem noB14779 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [53,47,43,23,19,29,79] 33) : False := by
  by_cases hz : 59 ∈ P
  · exact noB14664 C (incl hs hz (by decide))
  · exact noB14778 C (excl hs hz)

theorem noB14780 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [47,43,23,19,29,79] 33) : False := by
  by_cases hz : 53 ∈ P
  · exact noB14601 C (incl hs hz (by decide))
  · exact noB14779 C (excl hs hz)

theorem noB14781 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [43,23,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB14508 C (incl hs hz (by decide))
  · exact noB14780 C (excl hs hz)

theorem noB14782 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [23,19,29,79] 33) : False := by
  by_cases hz : 43 ∈ P
  · exact noB14036 C (incl hs hz (by decide))
  · exact noB14781 C (excl hs hz)

theorem noB14783 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,11,5,7,17,67,83,331,661] [23,19,29,79] 17) : False := noB14782 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB14832 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,43,11,5,7,17,67,83,331,661] [31,23,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.W 65 [3] (.W 127 [3,5] .L)) (.W 65 [3,5] (.B 71 (.W 127 [3,5] .L) (.B 89 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L))))) (.B 59 (.W 65 [3,5] (.B 71 (.W 127 [3,5] .L) (.B 107 (.W 127 [3,5] .L) (.B 127 (.W 129 [3,5] (.W 191 [3,5,7,11] .L)) (.W 129 [3,5] .L))))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5] .L) (.B 107 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L))) (.B 89 (.B 107 (.W 127 [3,5] .L) (.W 127 [3,5] .L)) (.B 107 (.W 127 [3,5,7] .L) (.W 127 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14880 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,11,5,7,17,67,83,331,661] [47,31,23,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.W 65 [3,5] (.B 71 (.W 127 [3,5] .L) (.W 127 [3,5] .L))) (.W 65 [3,5] (.B 71 (.W 127 [3,5,7] .L) (.B 89 (.W 127 [3,5] .L) (.W 107 [3,5,7] .L))))) (.B 59 (.W 65 [3,5] (.B 71 (.B 107 (.W 127 [3,5] .L) (.W 127 [3,5] .L)) (.B 107 (.W 127 [3,5] .L) (.W 127 [3,5] .L)))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [5] .L) (.B 107 (.W 127 [5,7] .L) (.W 127 [5,7] .L))) (.B 89 (.W 107 [5] .L) (.B 107 (.W 127 [5,7] .L) (.W 127 [5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14881 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [43,11,5,7,17,67,83,331,661] [31,23,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB14832 C (incl hs hz (by decide))
  · exact noB14880 C (excl hs hz)

theorem noB14960 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [11,5,7,17,67,83,331,661] [43,31,23,19,29,79] 33) : False := sound C (.B 47 (.B 53 (.B 59 (.W 65 [3] (.W 127 [3,5] .L)) (.W 65 [3,5] (.B 71 (.W 109 [3] .L) (.B 89 (.W 127 [3] .L) (.W 109 [3,5,7] .L))))) (.B 59 (.W 65 [3,5] (.B 71 (.W 127 [3,5] .L) (.B 107 (.W 127 [3,5] .L) (.W 127 [3,5] .L)))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5] .L) (.B 107 (.W 109 [3] .L) (.W 109 [3,5,7] .L))) (.B 89 (.W 107 [3,5] .L) (.B 107 (.W 109 [3,5,7] .L) (.B 109 (.W 127 [3,5] .L) (.W 127 [3,5,7] .L)))))))) (.B 53 (.B 59 (.W 65 [3,5] (.B 71 (.W 127 [3] .L) (.W 127 [3,5] .L))) (.W 65 [3,5] (.B 71 (.W 109 [3,5,7] .L) (.W 89 [3,5,7] .L)))) (.B 59 (.W 65 [3,5] (.B 71 (.W 107 [3,5] .L) (.W 107 [3,5] .L))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5] .L) (.W 107 [3,5,7] .L)) (.B 89 (.W 107 [3,5] .L) (.W 107 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB14961 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [11,5,7,17,67,83,331,661] [31,23,19,29,79] 33) : False := by
  by_cases hz : 43 ∈ P
  · exact noB14881 C (incl hs hz (by decide))
  · exact noB14960 C (excl hs hz)

theorem noB14962 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [11,5,7,17,67,83,331,661] [31,23,19,29,79] 17) : False := noB14961 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB14963 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [11,5,7,17,67,83,331,661] [23,19,29,79] 17) : False := by
  by_cases hz : 31 ∈ P
  · exact noB14783 C (incl hs hz (by decide))
  · exact noB14962 C (excl hs hz)

theorem noB14964 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [11,5,7,17,67,83,331,661] [19,29,79] 17) : False := by
  by_cases hz : 23 ∈ P
  · exact noB13279 C (incl hs hz (by decide))
  · exact noB14963 C (excl hs hz)

theorem noB14965 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [11,5,7,17,67,83,331,661] [19,29,79] 9) : False := noB14964 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB15053 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,23,5,7,17,67,83,331,661] [11,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.B 61 (.W 65 [3] (.W 127 [3,5,7,11] .L)) (.W 65 [3] (.W 127 [3,5,7] .L))) (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,7,11] .L) (.B 89 (.W 127 [3,7,11] .L) (.W 127 [3,5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.W 127 [3,7] .L) (.B 89 (.W 127 [3,7] .L) (.W 127 [3,5,7] .L)))))) (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,5,7,11] .L) (.B 107 (.W 127 [3,5,7,11] .L) (.W 127 [3,5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.W 127 [3,5,7] .L) (.B 107 (.W 127 [3,5,7] .L) (.W 127 [3,5,7] .L))))) (.B 61 (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5,7,11] .L) (.B 107 (.W 127 [3,7,11] .L) (.W 127 [3,5,7,11] .L))) (.B 89 (.B 107 (.W 127 [3,7,11] .L) (.W 127 [3,5,7,11] .L)) (.B 107 (.W 127 [3,5,7,11] .L) (.W 127 [3,5,7,11] .L))))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5,7] .L) (.B 107 (.W 127 [3,7] .L) (.W 127 [3,5,7] .L))) (.B 89 (.W 107 [3,5,7] .L) (.B 107 (.W 127 [3,5,7] .L) (.W 127 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs

theorem noB15138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,5,7,17,67,83,331,661] [47,11,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,7,11] .L) (.W 127 [3,5,7,11] .L))) (.W 65 [3,5] (.B 71 (.W 127 [3,7] .L) (.W 127 [3,5,7] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,5,7,11] .L) (.B 89 (.W 127 [3,5,7,11] .L) (.W 107 [3,5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.W 127 [3,5,7] .L) (.B 89 (.W 127 [3,5,7] .L) (.W 107 [3,5,7] .L)))))) (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.B 107 (.W 127 [3,7,11] .L) (.W 127 [3,5,7,11] .L)) (.B 107 (.W 127 [3,5,7,11] .L) (.W 127 [3,5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.W 107 [3,5,7] .L) (.W 107 [3,5,7] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [5,7,11] .L) (.B 107 (.W 127 [5,7,11] .L) (.W 127 [5,7,11] .L))) (.B 89 (.W 107 [5,7,11] .L) (.B 107 (.W 127 [5,7,11] .L) (.W 127 [5,7,11] .L))))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5,7] .L) (.W 107 [3,5,7] .L)) (.B 89 (.W 107 [3,5,7] .L) (.W 107 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB15139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,5,7,17,67,83,331,661] [11,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB15053 C (incl hs hz (by decide))
  · exact noB15138 C (excl hs hz)

theorem noB15140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,23,5,7,17,67,83,331,661] [11,19,29,79] 17) : False := noB15139 C (extend (F := []) C hs (by decide +kernel))

theorem noB15190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,5,7,17,67,83,331,661] [31,11,19,29,79] 17) : False := sound C (.W 33 [] (.B 47 (.B 53 (.B 59 (.W 65 [3] (.W 127 [3,5,7] .L)) (.W 65 [3,5] (.B 71 (.W 127 [3,7] .L) (.W 89 [3,5,7] .L)))) (.B 59 (.W 65 [3,5] (.B 71 (.W 127 [3,5,7] .L) (.W 107 [3,5,7] .L))) (.W 65 [3,5] (.B 71 (.W 89 [3,5,7] .L) (.B 89 (.W 107 [3,5,7] .L) (.W 107 [3,5,7] .L)))))) (.B 53 (.B 59 (.W 65 [3,5] (.W 71 [3,5,7] .L)) (.W 65 [3,5] (.W 71 [3,5,7] .L))) (.B 59 (.W 65 [3,5] (.B 71 (.W 107 [3,5,7] .L) (.W 107 [3,5,7] .L))) (.W 65 [3,5] (.B 71 (.W 89 [5,7] .L) (.W 89 [5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB15191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [23,5,7,17,67,83,331,661] [11,19,29,79] 17) : False := by
  by_cases hz : 31 ∈ P
  · exact noB15140 C (incl hs hz (by decide))
  · exact noB15190 C (excl hs hz)

theorem noB15261 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [47,31,5,7,17,67,83,331,661] [23,11,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,11] .L) (.W 127 [3,5,11] .L))) (.W 65 [3,5] (.B 71 (.W 127 [3] .L) (.W 127 [3,5] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,5,7,11] .L) (.B 89 (.W 127 [3,5,11] .L) (.W 107 [3,5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.W 127 [3,5,7] .L) (.W 89 [3,5,7] .L))))) (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.W 107 [3,5,11] .L) (.W 107 [3,5,11] .L))) (.W 65 [3,5] (.B 71 (.W 107 [3,5] .L) (.W 107 [3,5] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5,11] .L) (.W 107 [3,5,7,11] .L)) (.B 89 (.W 107 [3,5,11] .L) (.W 107 [3,5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.B 89 (.W 127 [3,5] .L) (.W 107 [3,5,7] .L)) (.B 89 (.W 107 [3,5] .L) (.W 107 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs

theorem noB15319 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,5,7,17,67,83,331,661] [47,23,11,19,29,79] 33) : False := sound C (.B 53 (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.W 127 [3,5,11] .L) (.W 107 [3,5,11] .L))) (.W 65 [3,5] (.B 71 (.W 127 [3,5] .L) (.W 107 [3,5] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.W 89 [3,5,7,11] .L) (.W 89 [3,5,7,11] .L))) (.W 65 [3,5] (.B 71 (.W 89 [3,5,7] .L) (.W 89 [3,5,7] .L))))) (.B 59 (.B 61 (.W 65 [3,5] (.B 71 (.W 107 [3,5,11] .L) (.W 107 [3,5,11] .L))) (.W 65 [3,5] (.B 71 (.W 107 [3,5] .L) (.W 107 [3,5] .L)))) (.B 61 (.W 65 [3,5] (.B 71 (.W 89 [5,7,11] .L) (.B 89 (.W 107 [5,11] .L) (.W 107 [5,7,11] .L)))) (.W 65 [3,5] (.B 71 (.W 89 [3,5,7] .L) (.W 89 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB15320 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,5,7,17,67,83,331,661] [23,11,19,29,79] 33) : False := by
  by_cases hz : 47 ∈ P
  · exact noB15261 C (incl hs hz (by decide))
  · exact noB15319 C (excl hs hz)

theorem noB15321 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [31,5,7,17,67,83,331,661] [23,11,19,29,79] 17) : False := noB15320 C (extend (F := []) C hs (by decide +kernel))

theorem noB15355 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [5,7,17,67,83,331,661] [31,23,11,19,29,79] 17) : False := sound C (.W 33 [] (.B 47 (.B 53 (.B 59 (.W 65 [3,5] .L) (.W 65 [3,5] .L)) (.B 59 (.W 65 [3,5] (.B 71 (.W 107 [3,5] .L) (.W 107 [3,5] .L))) (.W 65 [3,5] (.B 71 (.W 89 [3,5,7] .L) (.W 89 [3,5,7] .L))))) (.B 53 (.B 59 (.W 65 [3,5] .L) (.W 65 [3,5] .L)) (.B 59 (.W 65 [3,5] (.W 71 [3,5] .L)) (.W 65 [3,5] (.W 71 [5,7] .L)))))) _ _ _ (by decide +kernel) hs

theorem noB15356 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [5,7,17,67,83,331,661] [23,11,19,29,79] 17) : False := by
  by_cases hz : 31 ∈ P
  · exact noB15321 C (incl hs hz (by decide))
  · exact noB15355 C (excl hs hz)

theorem noB15357 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [5,7,17,67,83,331,661] [11,19,29,79] 17) : False := by
  by_cases hz : 23 ∈ P
  · exact noB15191 C (incl hs hz (by decide))
  · exact noB15356 C (excl hs hz)

theorem noB15358 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [5,7,17,67,83,331,661] [11,19,29,79] 9) : False := noB15357 C (extend (F := [3]) C hs (by decide +kernel))

theorem noB15359 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [5,7,17,67,83,331,661] [19,29,79] 9) : False := by
  by_cases hz : 11 ∈ P
  · exact noB14965 C (incl hs hz (by decide))
  · exact noB15358 C (excl hs hz)

theorem noB15360 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hs : St P [5,7,17,67,83,331,661] [19,29,79] 5) : False := noB15359 C (extend (F := []) C hs (by decide +kernel))


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)

theorem forceB {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hfive : 5 ∣ n) (hlo : 64 ≤ padicValNat 2 n) :
    19 ∣ n ∨ 29 ∣ n ∨ 79 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he, ha] at E
  have h5mem : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    have hpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), hfive, hn0⟩
    simpa using hpf
  have dvdn : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), q ∣ n := fun q hq =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h5mem dvdn
  generalize padicValNat 2 n = m at E hlo
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 11) (by norm_num)) E
  have h67d : 67 ∣ 1 + 3 ^ 11 := by norm_num
  have h661d : 661 ∣ 1 + 3 ^ 11 := by norm_num
  have g67 := S7 67 (by norm_num) (by norm_num) (hn3 (by norm_num)) h67d
  have g661 := S7 661 (by norm_num) (by norm_num) (hn3 (by norm_num)) h661d
  have g17 := S1 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) 67 g67 (by norm_num)
  have g331 := S1 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) 661 g661 (by norm_num)
  have g83 := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 g331 (by norm_num)
  have g7 := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 83 g83 (by norm_num)
  have hled : ¬ 3 ^ 12 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 11 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) :=
      (show 3 ^ 11 * 3 = 3 ^ 12 by norm_num) ▸ hd.mul_left _
    rw [E] at h1
    have h2 : 3 ^ 11 * 3 ∣ 3 ^ 11 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 11 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 11 : ℕ) = 177148 := by norm_num
  have e2 : (3 ^ 11 : ℕ) = 177147 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hcl := fun p hp => ⟨S8 67 (by norm_num) (by norm_num) (hn3 (by norm_num)) h67d p hp,
        S8 661 (by norm_num) (by norm_num) (hn3 (by norm_num)) h661d p hp⟩
      led := hled
      hm := by omega }
  have initial : St P [5, 7, 17, 67, 83, 331, 661] [] 5 := by
    refine ⟨fun x hx => ?_, by decide, fun y hy => by simp at hy, fun p hp hp5 => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hp h3P | exact absurd hpp (by norm_num)
  obtain ⟨hX, hn, _, hall⟩ := initial
  by_contra! hfail
  have ha : 19 ∉ P := fun hp => hfail.1 (dvdn _ hp)
  have hb : 29 ∉ P := fun hp => hfail.2.1 (dvdn _ hp)
  have hc : 79 ∉ P := fun hp => hfail.2.2 (dvdn _ hp)
  exact noB15360 C ⟨hX, hn, by simp [ha, hb, hc], hall⟩

end OMA.P_Finnders1052Supplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2.H2 := fun n hp hu he hf hl =>
  OMA.P_Finnders1052Supplier.forceB hp hu he hf hl
