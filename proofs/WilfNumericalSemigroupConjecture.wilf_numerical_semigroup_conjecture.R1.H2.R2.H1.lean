import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2

/-!
# Proof of `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H1`

Wilf's inequality `c ≤ e · n` for numerical semigroups with `m ≤ 2 e` (and `3 m < c`), following
A. Sammartano, *Numerical semigroups with large embedding dimension satisfy Wilf's conjecture*,
Semigroup Forum 85 (2012), arXiv:1111.1863, Theorem 18 with Lemmas 6 and 14–17.

Outline. Let `w1 < w2` be the two least nonzero Apéry elements with respect to `m`, write
`c = L m + ρ` with `1 ≤ ρ ≤ m`, `a = ⌊w1 / m⌋`, `b = ⌊w2 / m⌋`.
* Every nonzero Apéry element that is not a minimal generator is a sum of two nonzero Apéry
  elements, and there are exactly `m - e` of them (`card_NA`, `NA_decomp`).
* `m ≤ e + 2`: the non-maximal Apéry elements number at least `m - e`, so the type is at most
  `e - 1`, and the type bound `c ≤ (t + 1) n` (`WilfProof.count_peaks`) concludes (Lemma 6).
* `m ≥ e + 3`: `w2 < c` (Lemma 16) and `w1 + w2 < c + m` (Lemma 14, so `a + b ≤ L + 1`).
  Below `L m` lie the multiples of `m` and the classes of `w1` and `w2`, so
  `n ≥ 3 L - a - b + n_L`, where `n_L` counts the elements of `S` in `[L m, c)`.
  Then `a + b = L + 1` gives `n_L ≥ 3` (Lemma 15); `n_L ≥ 2` or a third Apéry element below
  `L m` gives `n ≥ 2 L + 2`; otherwise every other nonzero Apéry element is at least `c`, so
  `m = e + 3` and `ρ ≤ m - 2` (Lemma 17), which suffices for `m ≥ 7`; for `m ≤ 6` we have `e ≤ 3`.
* The case `e ≤ 3` and the type bound use the merged proof of
  `WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three` (Fröberg–Gottlieb–
  Häggkvist 1987, Theorem 20) by @irwincollin, copied unchanged below as namespace `WilfProof`.
-/

namespace WilfProof

open AddSubmonoid WilfNumericalSemigroupConjecture

private def atoms (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma atom_ind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ atoms S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0; · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

private def peak (S : AddSubmonoid ℕ) (f : ℕ) : Prop := f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma count_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, peak S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bound (x : ℕ) (hx : x ∉ S) : x < S.conductor := lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    have hgn : g ∉ S := (Finset.mem_filter.1 hg).2
    let T := (Finset.range S.conductor).filter fun s => s ∈ S ∧ g + s ∉ S
    have hT : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bound g hgn; omega), S.zero_mem, by simpa using hgn⟩⟩
    let m := T.max' hT
    obtain ⟨hm, hmS, hgm⟩ := Finset.mem_filter.1 (T.max'_mem hT)
    have hpk : peak S (g + m) := ⟨hgm, fun s hs hpos => by
      by_contra hbad
      have := T.le_max' (m + s) (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := bound _ hbad; omega), S.add_mem hmS hs, by simpa [Nat.add_assoc] using hbad⟩)
      omega⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ hpk, Finset.mem_filter.2 ⟨hm, hmS⟩⟩, by omega⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

private def corner (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)
private def notch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

private lemma corner_bound (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, notch D i j → notch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, corner D i j → (i, j) ∈ T := by
  classical
  have height {i j l} (h : corner D i j) (h' : corner D i l) : j = l := by
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact (h.2.2 (down le_rfl hlt h'.1)).elim
    · rfl
    · exact (h'.2.2 (down le_rfl hgt h.1)).elim
  have step {i j k l} (h : corner D i j) (h' : corner D k l) (hlt : i < k) : ∃ u, notch D i u := by
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ down hlt (Nat.zero_le _) h'.1)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨u, by simpa [hu] using hf, down le_rfl (by omega) h.1, of_not_not (Nat.find_min hex (by omega))⟩
  by_cases h : ∃ i j, corner D i j
  · let i := Nat.find h
    obtain ⟨j, hj⟩ := Nat.find_spec h
    have hmin {k l} (hk : corner D k l) : i ≤ k := Nat.find_min' h ⟨l, hk⟩
    by_cases hnext : ∃ k l, i < k ∧ corner D k l
    · obtain ⟨k, l, hik, hl⟩ := hnext
      obtain ⟨u, hu⟩ := step hj hl hik
      have last {t v s w} (ht : i < t) (hv : corner D t v) (hw : corner D s w) : s ≤ t := by
        by_contra! hts; obtain ⟨_, hu'⟩ := step hv hw hts; exact ht.ne (unique hu hu')
      refine ⟨{(i, j), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hw => ?_⟩
      by_cases his : i = s
      · subst s; simp [height hj hw]
      · have hs : i < s := lt_of_le_of_ne (hmin hw) his
        have : s = k := le_antisymm (last hik hl hw) (last hs hw hl)
        subst s; simp [height hl hw]
    · refine ⟨{(i, j)}, by simp, fun s w hw => ?_⟩
      have : i = s := by by_contra hne; exact hnext ⟨s, w, lt_of_le_of_ne (hmin hw) hne, hw⟩
      subst s; simp [height hj hw]
  · exact ⟨∅, by simp, fun i j hj => (h ⟨i, j, hj⟩).elim⟩

private def standard (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

private lemma standard_down {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : standard a b c k l) : standard a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

private lemma notch_unique {a b c i j k l : ℕ}
    (h : notch (standard a b c) i j) (h' : notch (standard a b c) k l) : i = k := by
  classical
  have nmult {x y : ℕ} (hn : notch (standard a b c) x y) : ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.1 hn.1
    cases u with
    | succ u => exact (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at he ⊢; omega, by omega⟩).elim
    | zero => cases v with
      | zero => exact ⟨t, by simpa using he⟩
      | succ v => exact (hn.2.2 ⟨t, 0, v, by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢; omega, by omega⟩).elim
  have noright {x y z w : ℕ} (hx : notch (standard a b c) x y) (hz : notch (standard a b c) z w)
      (hxz : x < z) : False := by
    have hwy : w < y := by
      by_contra! hle; exact hx.1 (standard_down (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := nmult hx; obtain ⟨s, hs⟩ := nmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le; obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
    have hbal : p * b + t * a = q * c + s * a := by
      rw [hp] at hs; rw [hq] at ht; simp only [Nat.add_mul, Nat.one_mul] at ht hs; omega
    have hpb := standard_down (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
    have hqc := standard_down (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
    by_cases hts : t ≤ s
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
      rw [hd, Nat.add_mul] at hbal
      exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [hd, Nat.add_mul] at hbal
      exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega, Or.inl (by omega)⟩
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact (noright h h' hlt).elim
  · rfl
  · exact (noright h' h hgt).elim

private lemma mul_mem {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa using S.nsmul_mem ha k

private lemma gap_coeff_zero {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [Nat.succ_mul] at he; exact (hf ((show f = k * a + z by omega) ▸ S.add_mem (mul_mem ha k) hz)).elim

theorem main : type_of% @WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three := by
  classical
  intro S hS he
  have hfin : (atoms S).Finite := (Set.finite_Iio (2 * (S.conductor + 1))).subset fun x hx => by
    by_contra h; simp only [Set.mem_Iio, not_lt] at h
    exact hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  change (atoms S).ncard ≤ 3 at he
  have nz : (atoms S).ncard ≠ 0 := fun h => by
    have hn := (Set.ncard_eq_zero hfin).1 h
    have : S.conductor + 1 = 0 := atom_ind (P := (· = 0)) rfl (fun _ hx => by simp [hn] at hx) (by intros; omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (atoms S).ncard = 1 ∨ (atoms S).ncard = 2 ∨ (atoms S).ncard = 3 by omega) with h | h | h
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    have hm : a ∈ atoms S := by simp [ha]
    have hd : ∀ x ∈ S, a ∣ x := atom_ind (dvd_zero _)
      (fun t ht => by simp [show t = a by simpa [ha] using ht]) fun _ _ => dvd_add
    have hone : 1 ∈ S := (Nat.eq_one_of_dvd_one <|
      (Nat.dvd_add_iff_right (hd _ (hS.mem_of_conductor_le le_rfl))).2
        (hd _ (hS.mem_of_conductor_le (by omega)))) ▸ hm.2.1
    have h0 : S.conductor = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le fun n _ => by simpa using S.nsmul_mem hone n)
    simp [h0]
  · obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.1 h
    have ha : a ∈ atoms S := by simp [hab]
    have hb : b ∈ atoms S := by simp [hab]
    have gen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b := atom_ind ⟨0, 0, by simp⟩
      (fun x hx => by rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
                      · exact ⟨1, 0, by simp⟩
                      · exact ⟨0, 1, by simp⟩)
      fun _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩ => ⟨k + l, i + j, by rw [h1, h2]; ring⟩
    change S.conductor ≤ (atoms S).ncard * sporadicCount S; rw [h]
    by_cases hex : ∃ f, peak S f
    · obtain ⟨f, hf⟩ := hex
      have huniq {g : ℕ} (hg : peak S g) : g = f := by
        have rep (x : ℕ) (hx : peak S x) : ∃ i, x + a = i * b := by
          obtain ⟨k, i, he⟩ := gen _ (hx.2 _ ha.2.1 ha.1)
          exact ⟨i, by simpa [gap_coeff_zero hx.1 ha.2.1 (mul_mem hb.2.1 i) he] using he⟩
        have cmp {x y i j : ℕ} (hx : peak S x) (hy : peak S y) (ex : x + a = i * b)
            (ey : y + a = j * b) (hle : i ≤ j) : x = y := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [Nat.add_mul] at ey
          by_contra hne; exact hy.1 ((show y = x + d * b by omega) ▸ hx.2 _ (mul_mem hb.2.1 d) (by omega))
        obtain ⟨i, hi⟩ := rep g hg; obtain ⟨j, hj⟩ := rep f hf
        rcases le_total i j with hij | hji
        · exact cmp hg hf hi hj hij
        · exact (cmp hf hg hj hi hji).symm
      simpa using count_peaks hS {f} fun g hg => Finset.mem_singleton.2 (huniq hg)
    · have := count_peaks hS ∅ fun g hg => (hex ⟨g, hg⟩).elim
      simp at this; omega
  · obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.1 h
    have ha : a ∈ atoms S := by simp [habc]
    have hb : b ∈ atoms S := by simp [habc]
    have hc : c ∈ atoms S := by simp [habc]
    have gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c := atom_ind ⟨0, 0, 0, by simp⟩
      (fun x hx => by rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
                      · exact ⟨1, 0, 0, by simp⟩
                      · exact ⟨0, 1, 0, by simp⟩
                      · exact ⟨0, 0, 1, by simp⟩)
      fun _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩ => ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
    change S.conductor ≤ (atoms S).ncard * sporadicCount S; rw [h]
    obtain ⟨T, hcard, hT⟩ := corner_bound (standard a b c) standard_down notch_unique
    let val (p : ℕ × ℕ) := p.1 * b + p.2 * c - a
    have hpk := count_peaks hS (T.image val) fun f hf => by
      have hex : ∃ i j, f + a = i * b + j * c := by
        obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha.2.1 ha.1); rw [Nat.add_assoc] at he
        exact ⟨i, j, by simpa [gap_coeff_zero hf.1 ha.2.1 (S.add_mem (mul_mem hb.2.1 i) (mul_mem hc.2.1 j)) he] using he⟩
      obtain ⟨j, he⟩ := Nat.find_spec hex
      set i := Nat.find hex
      have hcor : corner (standard a b c) i j := ⟨
        fun ⟨t, u, v, eqn, ht⟩ => by
          rw [Nat.add_assoc] at eqn
          have hz := gap_coeff_zero hf.1 ha.2.1 (S.add_mem (mul_mem hb.2.1 u) (mul_mem hc.2.1 v)) (he.trans eqn)
          have := Nat.find_min' hex ⟨v, by simpa [hz] using he.trans eqn⟩; omega,
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hb.2.1 hb.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩,
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hc.2.1 hc.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩⟩
      exact Finset.mem_image.2 ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    exact hpk.trans (Nat.mul_le_mul_right _ (by have := Finset.card_image_le (s := T) (f := val); omega))

end WilfProof

namespace SammartanoWilf

open AddSubmonoid WilfNumericalSemigroupConjecture

open scoped Classical

/-- The data used throughout: the multiplicity `m` and the conductor `c`. -/
structure Setup (S : AddSubmonoid ℕ) (m c : ℕ) : Prop where
  mpos : 0 < m
  mmem : m ∈ S
  mmin : ∀ x, 0 < x → x ∈ S → m ≤ x
  cpos : 0 < c
  cmem : ∀ y, c ≤ y → y ∈ S

variable {S : AddSubmonoid ℕ} {m c : ℕ}

lemma mul_mem' (hm : m ∈ S) (k : ℕ) : k * m ∈ S := by
  simpa [smul_eq_mul] using S.nsmul_mem hm k

lemma add_mul_mem' (hm : m ∈ S) {v : ℕ} (hv : v ∈ S) (k : ℕ) : v + k * m ∈ S :=
  S.add_mem hv (mul_mem' hm k)

/-- `w` lies in the Apéry set of `S` with respect to `m`. -/
def IsAp (S : AddSubmonoid ℕ) (m w : ℕ) : Prop := w ∈ S ∧ ¬ (m ≤ w ∧ w - m ∈ S)

lemma IsAp.lt (H : Setup S m c) {w : ℕ} (hw : IsAp S m w) : w < c + m := by
  by_contra h
  exact hw.2 ⟨by omega, H.cmem _ (by omega)⟩

lemma IsAp.gt (H : Setup S m c) {w : ℕ} (hw : IsAp S m w) (hw0 : w ≠ 0) : m < w := by
  have h := H.mmin w (Nat.pos_of_ne_zero hw0) hw.1
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact h
  · exact (hw.2 ⟨h.le, by rw [← h, Nat.sub_self]; exact S.zero_mem⟩).elim

lemma isAp_zero (H : Setup S m c) : IsAp S m 0 :=
  ⟨S.zero_mem, fun h => by have := h.1; have := H.mpos; omega⟩

lemma ap_false_of_lt (H : Setup S m c) {v w : ℕ} (hv : IsAp S m v) (hw : IsAp S m w)
    (hlt : v < w) (h : v % m = w % m) : False := by
  obtain ⟨k, hk⟩ : m ∣ w - v := (Nat.modEq_iff_dvd' hlt.le).1 h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : m * (j + 1) = j * m + m := by ring
  apply hw.2
  refine ⟨by omega, ?_⟩
  have e2 : w - m = v + j * m := by omega
  rw [e2]
  exact add_mul_mem' H.mmem hv.1 _

lemma ap_eq_of_mod_eq (H : Setup S m c) {v w : ℕ} (hv : IsAp S m v) (hw : IsAp S m w)
    (h : v % m = w % m) : v = w := by
  rcases lt_trichotomy v w with hlt | heq | hgt
  · exact (ap_false_of_lt H hv hw hlt h).elim
  · exact heq
  · exact (ap_false_of_lt H hw hv hgt h.symm).elim

lemma ap_exists (H : Setup S m c) {r : ℕ} (hr : r < m) : ∃ w, IsAp S m w ∧ w % m = r := by
  have hex : ∃ x, x ∈ S ∧ x % m = r := by
    refine ⟨r + c * m, H.cmem _ ?_, ?_⟩
    · have : c ≤ c * m := by nlinarith [H.mpos]
      omega
    · rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hr
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, ?_⟩, (Nat.find_spec hex).2⟩
  rintro ⟨hle, hmem⟩
  have hmod : (Nat.find hex - m) % m = r := by
    have e : Nat.find hex = (Nat.find hex - m) + m := by omega
    have h2 := (Nat.find_spec hex).2
    rw [e, Nat.add_mod_right] at h2
    exact h2
  have h3 := Nat.find_min' hex ⟨hmem, hmod⟩
  have := H.mpos
  omega

/-- The Apéry set, as a finset. -/
noncomputable def apSet (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (Finset.range (c + m)).filter (IsAp S m)

lemma mem_apSet (H : Setup S m c) {w : ℕ} : w ∈ apSet S m c ↔ IsAp S m w := by
  unfold apSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.lt H, h⟩⟩

lemma card_apSet (H : Setup S m c) : (apSet S m c).card = m := by
  have himg : (apSet S m c).image (· % m) = Finset.range m := by
    ext r
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨w, -, rfl⟩
      exact Nat.mod_lt _ H.mpos
    · intro hr
      obtain ⟨w, hw, hwr⟩ := ap_exists H hr
      exact ⟨w, (mem_apSet H).2 hw, hwr⟩
  have hinj : Set.InjOn (· % m) (apSet S m c : Set ℕ) := by
    intro v hv w hw h
    exact ap_eq_of_mod_eq H ((mem_apSet H).1 (Finset.mem_coe.1 hv))
      ((mem_apSet H).1 (Finset.mem_coe.1 hw)) h
  calc (apSet S m c).card = ((apSet S m c).image (· % m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = m := by rw [himg, Finset.card_range]

/-- The nonzero Apéry elements. -/
noncomputable def A0 (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ := (apSet S m c).erase 0

lemma mem_A0 (H : Setup S m c) {w : ℕ} : w ∈ A0 S m c ↔ IsAp S m w ∧ w ≠ 0 := by
  unfold A0
  rw [Finset.mem_erase, mem_apSet H]
  tauto

lemma card_A0 (H : Setup S m c) : (A0 S m c).card + 1 = m := by
  unfold A0
  rw [Finset.card_erase_of_mem ((mem_apSet H).2 (isAp_zero H)), card_apSet H]
  have := H.mpos
  omega

lemma A0_gt (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : m < w :=
  ((mem_A0 H).1 hw).1.gt H ((mem_A0 H).1 hw).2

lemma A0_lt (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w < c + m :=
  ((mem_A0 H).1 hw).1.lt H

lemma A0_mem (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w ∈ S :=
  ((mem_A0 H).1 hw).1.1

lemma A0_mod_ne_zero (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w % m ≠ 0 := by
  intro h
  have := ap_eq_of_mod_eq H ((mem_A0 H).1 hw).1 (isAp_zero H) (by rw [h, Nat.zero_mod])
  exact ((mem_A0 H).1 hw).2 this

lemma A0_mod_inj (H : Setup S m c) {v w : ℕ} (hv : v ∈ A0 S m c) (hw : w ∈ A0 S m c)
    (h : v % m = w % m) : v = w :=
  ap_eq_of_mod_eq H ((mem_A0 H).1 hv).1 ((mem_A0 H).1 hw).1 h

/-- The minimal generators (atoms), exactly the set counted by `embeddingDim`. -/
def atomSet (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}

noncomputable def Gf (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (Finset.range (c + m)).filter (· ∈ atomSet S)

lemma atom_lt (H : Setup S m c) {x : ℕ} (hx : x ∈ atomSet S) : x < c + m := by
  simp only [atomSet, Set.mem_ofPred_eq] at hx
  by_contra h
  have := H.cpos
  exact hx.2.2 ⟨m, x - m, H.mpos, by omega, H.mmem, H.cmem _ (by omega), by omega⟩

lemma embeddingDim_eq (H : Setup S m c) : S.embeddingDim = (Gf S m c).card := by
  have hset : ((Gf S m c : Finset ℕ) : Set ℕ) = atomSet S := by
    ext x
    rw [Finset.mem_coe]
    unfold Gf
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨atom_lt H h, h⟩⟩
  show (atomSet S).ncard = _
  rw [← hset, Set.ncard_coe_finset]

lemma m_mem_Gf (H : Setup S m c) : m ∈ Gf S m c := by
  unfold Gf
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by have := H.cpos; omega, ?_⟩
  simp only [atomSet, Set.mem_ofPred_eq]
  refine ⟨H.mpos, H.mmem, ?_⟩
  rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
  have := H.mmin a ha haS
  have := H.mmin b hb hbS
  omega

lemma Gf_erase_sub (H : Setup S m c) : (Gf S m c).erase m ⊆ A0 S m c := by
  intro x hx
  rw [Finset.mem_erase] at hx
  obtain ⟨hxm, hx⟩ := hx
  unfold Gf at hx
  rw [Finset.mem_filter] at hx
  have hat := hx.2
  simp only [atomSet, Set.mem_ofPred_eq] at hat
  obtain ⟨hx0, hxS, hxa⟩ := hat
  rw [mem_A0 H]
  refine ⟨⟨hxS, ?_⟩, by omega⟩
  rintro ⟨hle, hmem⟩
  exact hxa ⟨m, x - m, H.mpos, by omega, H.mmem, hmem, by omega⟩

/-- The nonzero Apéry elements that are not minimal generators. -/
noncomputable def NA (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  A0 S m c \ (Gf S m c).erase m

lemma NA_sub {x : ℕ} (hx : x ∈ NA S m c) : x ∈ A0 S m c := by
  unfold NA at hx
  exact (Finset.mem_sdiff.1 hx).1

lemma card_NA (H : Setup S m c) : (NA S m c).card + S.embeddingDim = m := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Gf_erase_sub H)
  have h2 := Finset.card_erase_of_mem (m_mem_Gf H)
  have h3 := card_A0 H
  have h4 : 1 ≤ (Gf S m c).card := Finset.card_pos.2 ⟨m, m_mem_Gf H⟩
  rw [embeddingDim_eq H]
  unfold NA
  omega

lemma NA_decomp (H : Setup S m c) {v : ℕ} (hv : v ∈ NA S m c) :
    ∃ a b, a ∈ A0 S m c ∧ b ∈ A0 S m c ∧ v = a + b := by
  have hvA := NA_sub hv
  unfold NA at hv
  have hvG := (Finset.mem_sdiff.1 hv).2
  have hvA' := (mem_A0 H).1 hvA
  have hvm : v ≠ m := by
    intro h
    rw [h] at hvA'
    exact hvA'.1.2 ⟨le_rfl, by rw [Nat.sub_self]; exact S.zero_mem⟩
  have hnot : v ∉ atomSet S := by
    intro hat
    apply hvG
    rw [Finset.mem_erase]
    refine ⟨hvm, ?_⟩
    unfold Gf
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hvA'.1.lt H, hat⟩
  simp only [atomSet, Set.mem_ofPred_eq, not_and, not_not] at hnot
  obtain ⟨a, b, ha, hb, haS, hbS, hab⟩ := hnot (Nat.pos_of_ne_zero hvA'.2) hvA'.1.1
  refine ⟨a, b, ?_, ?_, hab⟩
  · rw [mem_A0 H]
    refine ⟨⟨haS, ?_⟩, by omega⟩
    rintro ⟨hle, hmem⟩
    apply hvA'.1.2
    refine ⟨by omega, ?_⟩
    have := S.add_mem hmem hbS
    rwa [show a - m + b = v - m by omega] at this
  · rw [mem_A0 H]
    refine ⟨⟨hbS, ?_⟩, by omega⟩
    rintro ⟨hle, hmem⟩
    apply hvA'.1.2
    refine ⟨by omega, ?_⟩
    have := S.add_mem haS hmem
    rwa [show a + (b - m) = v - m by omega] at this

/-- Every non-generator nonzero Apéry element is a sum of two nonzero Apéry elements; so a set
`T` containing every such sum below `c + m` bounds the number of non-generators. -/
lemma card_NA_le (H : Setup S m c) (T : Finset ℕ)
    (hT : ∀ a b, a ∈ A0 S m c → b ∈ A0 S m c → a + b < c + m → a + b ∈ T) :
    (NA S m c).card ≤ T.card := by
  apply Finset.card_le_card
  intro v hv
  have hvA := NA_sub hv
  obtain ⟨a, b, ha, hb, rfl⟩ := NA_decomp H hv
  exact hT a b ha hb (A0_lt H hvA)

lemma exists_w12 (H : Setup S m c) (hm3 : 3 ≤ m) : ∃ w1 w2, w1 ∈ A0 S m c ∧ w2 ∈ A0 S m c ∧
    w1 < w2 ∧ (∀ x ∈ A0 S m c, w1 ≤ x) ∧ (∀ x ∈ A0 S m c, x ≠ w1 → w2 ≤ x) := by
  have hc := card_A0 H
  have hne : (A0 S m c).Nonempty := Finset.card_pos.1 (by omega)
  have hw1 : (A0 S m c).min' hne ∈ A0 S m c := Finset.min'_mem _ _
  have hne2 : ((A0 S m c).erase ((A0 S m c).min' hne)).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem hw1]
    omega
  have hw2 := Finset.min'_mem _ hne2
  rw [Finset.mem_erase] at hw2
  refine ⟨(A0 S m c).min' hne, ((A0 S m c).erase ((A0 S m c).min' hne)).min' hne2, hw1, hw2.2,
    ?_, fun x hx => Finset.min'_le _ _ hx,
    fun x hx hx1 => Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hx1, hx⟩)⟩
  exact lt_of_le_of_ne (Finset.min'_le _ _ hw2.2) (Ne.symm hw2.1)

section W12

variable {w1 w2 : ℕ} (H : Setup S m c) (hw1 : w1 ∈ A0 S m c) (hw2 : w2 ∈ A0 S m c)
  (h1 : ∀ x ∈ A0 S m c, w1 ≤ x) (h2 : ∀ x ∈ A0 S m c, x ≠ w1 → w2 ≤ x)
include H hw1 hw2 h1 h2

/-- Sammartano, Lemma 14 (in the form `w1 + w2 < c + m`). -/
lemma lemma14 (he : S.embeddingDim + 2 ≤ m) : w1 + w2 < c + m := by
  by_contra hcon
  have hc1 := card_NA_le H {w1 + w1} (fun a b ha hb hab => by
    rw [Finset.mem_singleton]
    by_cases ha1 : a = w1
    · by_cases hb1 : b = w1
      · rw [ha1, hb1]
      · have := h2 b hb hb1
        have := h1 a ha
        omega
    · have := h2 a ha ha1
      have := h1 b hb
      omega)
  rw [Finset.card_singleton] at hc1
  have := card_NA H
  omega

/-- Sammartano, Lemma 16 (in the form `w2 < c`). -/
lemma lemma16 (he : S.embeddingDim + 3 ≤ m) : w2 < c := by
  by_contra hcon
  have hc1 := card_NA_le H {w1 + w1} (fun a b ha hb hab => by
    rw [Finset.mem_singleton]
    by_cases ha1 : a = w1
    · by_cases hb1 : b = w1
      · rw [ha1, hb1]
      · have := h2 b hb hb1
        have := A0_gt H ha
        omega
    · have := h2 a ha ha1
      have := A0_gt H hb
      omega)
  rw [Finset.card_singleton] at hc1
  have := card_NA H
  omega

/-- The core of Sammartano, Lemma 17: if every nonzero Apéry element other than `w1, w2` is at
least `c`, then `m - e ≤ 3`. -/
lemma lemma17 (hall : ∀ x ∈ A0 S m c, x ≠ w1 → x ≠ w2 → c ≤ x) :
    m ≤ S.embeddingDim + 3 := by
  have hc1 := card_NA_le H {w1 + w1, w1 + w2, w2 + w2} (fun a b ha hb hab => by
    have hA : a = w1 ∨ a = w2 := by
      by_contra hn
      push Not at hn
      have := hall a ha hn.1 hn.2
      have := A0_gt H hb
      omega
    have hB : b = w1 ∨ b = w2 := by
      by_contra hn
      push Not at hn
      have := hall b hb hn.1 hn.2
      have := A0_gt H ha
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Nat.add_comm _ _))
    · exact Or.inr (Or.inr rfl))
  have h3 : ({w1 + w1, w1 + w2, w2 + w2} : Finset ℕ).card ≤ 3 := Finset.card_le_three
  have := card_NA H
  omega

end W12

/-- The non-maximal nonzero Apéry elements. -/
noncomputable def NM (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (A0 S m c).filter (fun x => ∃ y ∈ A0 S m c, x + y ∈ A0 S m c)

lemma mem_NM {a b : ℕ} (ha : a ∈ A0 S m c) (hb : b ∈ A0 S m c) (hab : a + b ∈ A0 S m c) :
    a ∈ NM S m c := by
  unfold NM
  rw [Finset.mem_filter]
  exact ⟨ha, b, hb, hab⟩

/-- Sammartano, Lemma 6, through the type bound `c ≤ (t + 1) n` of Fröberg, Gottlieb and
Häggkvist (`WilfProof.count_peaks`): if `m ≤ e + 2` then Wilf's inequality holds. -/
lemma small_gap (H : Setup S m S.conductor) (hS : S.IsNumericalSemigroup)
    (he : m ≤ S.embeddingDim + 2) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set c := S.conductor with hc
  let P := (Finset.range c).filter (WilfProof.peak S)
  have hP : ∀ f, WilfProof.peak S f → f ∈ P := by
    intro f hf
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hf⟩
    by_contra h
    exact hf.1 (H.cmem _ (by omega))
  have hcount := WilfProof.count_peaks hS P hP
  have himg : P.image (· + m) ⊆ A0 S m c \ NM S m c := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    rw [Finset.mem_filter] at hf
    have hpk := hf.2
    have hfm : f + m ∈ A0 S m c := by
      rw [mem_A0 H]
      refine ⟨⟨hpk.2 m H.mmem H.mpos, ?_⟩, by have := H.mpos; omega⟩
      rintro ⟨-, h⟩
      rw [Nat.add_sub_cancel] at h
      exact hpk.1 h
    rw [Finset.mem_sdiff]
    refine ⟨hfm, ?_⟩
    unfold NM
    rw [Finset.mem_filter]
    rintro ⟨-, y, hy, hy2⟩
    have hy' := (mem_A0 H).1 hy
    have hy2' := (mem_A0 H).1 hy2
    apply hy2'.1.2
    refine ⟨by omega, ?_⟩
    have := hpk.2 y hy'.1.1 (Nat.pos_of_ne_zero hy'.2)
    rwa [show f + m + y - m = f + y by omega]
  have hcardP : P.card ≤ (A0 S m c \ NM S m c).card := by
    have := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ (add_left_injective m)] at this
  have hNMsub : NM S m c ⊆ A0 S m c := Finset.filter_subset _ _
  have hsd := Finset.card_sdiff_add_card_eq_card hNMsub
  have hA := card_A0 H
  have hNA := card_NA H
  have hNM : m ≤ S.embeddingDim + (NM S m c).card := by
    rcases Nat.lt_or_ge S.embeddingDim m with hlt | hge
    · obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (NA S m c).card by omega)
      have hvA := NA_sub hv
      obtain ⟨a, b, ha, hb, rfl⟩ := NA_decomp H hv
      have haNM : a ∈ NM S m c := mem_NM ha hb hvA
      by_cases h1 : S.embeddingDim + 1 = m
      · have := Finset.card_pos.2 ⟨a, haNM⟩
        omega
      · have h2 : 1 < (NA S m c).card := by omega
        obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 h2
        have huA := NA_sub hu
        have hwA := NA_sub hw
        obtain ⟨a1, b1, ha1, hb1, rfl⟩ := NA_decomp H hu
        obtain ⟨a2, b2, ha2, hb2, rfl⟩ := NA_decomp H hw
        by_contra hlt2
        have hle1 : (NM S m c).card ≤ 1 := by omega
        rw [Finset.card_le_one] at hle1
        have m1 := mem_NM ha1 hb1 huA
        have m2 := mem_NM hb1 ha1 (by rwa [Nat.add_comm] at huA)
        have m3 := mem_NM ha2 hb2 hwA
        have m4 := mem_NM hb2 ha2 (by rwa [Nat.add_comm] at hwA)
        have e1 := hle1 _ m1 _ m2
        have e2 := hle1 _ m1 _ m3
        have e3 := hle1 _ m1 _ m4
        exact huw (by omega)
    · omega
  calc c ≤ (P.card + 1) * sporadicCount S := hcount
    _ ≤ S.embeddingDim * sporadicCount S := Nat.mul_le_mul_right _ (by omega)

lemma arith_main (c m e n L : ℕ) (hc : c ≤ L * m + m) (hme : m ≤ 2 * e) (hn : 2 * L + 2 ≤ n) :
    c ≤ e * n := by
  have h1 : (L + 1) * m ≤ (L + 1) * (2 * e) := Nat.mul_le_mul_left _ hme
  have h2 : e * (2 * L + 2) ≤ e * n := Nat.mul_le_mul_left _ hn
  nlinarith

lemma arith_last (c m e n L : ℕ) (hm : m = e + 3) (hm7 : 7 ≤ m) (hL : 1 ≤ L)
    (hc : c + 2 ≤ L * m + m) (hn : 2 * L + 1 ≤ n) : c ≤ e * n := by
  subst hm
  have h1 : e * (2 * L + 1) ≤ e * n := Nat.mul_le_mul_left _ hn
  have h2 : 4 * L ≤ e * L := Nat.mul_le_mul_right _ (by omega)
  nlinarith

lemma three_le_card {s : Finset ℕ} {x y z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ s.card := by
  have hsub : ({x, y, z} : Finset ℕ) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Finset ℕ).card = 3 := Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- Sammartano, Theorem 18, in the case `m ≥ e + 3`. -/
lemma large_gap (H : Setup S m S.conductor) (hS : S.IsNumericalSemigroup)
    (h3 : 3 * m < S.conductor) (h2e : m ≤ 2 * S.embeddingDim) (he3 : S.embeddingDim + 3 ≤ m) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set c := S.conductor with hc
  set e := S.embeddingDim with he
  obtain ⟨w1, w2, hw1, hw2, hw12, h1, h2⟩ := exists_w12 H (by omega)
  have hw2c : w2 < c := lemma16 H hw1 hw2 h1 h2 he3
  have h14 : w1 + w2 < c + m := lemma14 H hw1 hw2 h1 h2 (by omega)
  -- the last interval
  set L := (c - 1) / m with hL
  have hLm : L * m ≤ c - 1 := Nat.div_mul_le_self _ _
  have hcL : c - 1 < L * m + m := Nat.lt_div_mul_add H.mpos
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, Nat.zero_mul] at hcL
      omega
    · exact h0
  -- residues and quotients of `w1, w2`
  set a := w1 / m with ha
  set r1 := w1 % m with hr1
  set b := w2 / m with hb
  set r2 := w2 % m with hr2
  have hw1d : a * m + r1 = w1 := Nat.div_add_mod' w1 m
  have hw2d : b * m + r2 = w2 := Nat.div_add_mod' w2 m
  have hr1m : r1 < m := Nat.mod_lt _ H.mpos
  have hr2m : r2 < m := Nat.mod_lt _ H.mpos
  have hr10 : r1 ≠ 0 := A0_mod_ne_zero H hw1
  have hr20 : r2 ≠ 0 := A0_mod_ne_zero H hw2
  have hr12 : r1 ≠ r2 := fun h => (Nat.ne_of_lt hw12) (A0_mod_inj H hw1 hw2 h)
  have hab : a ≤ b := Nat.div_le_div_right hw12.le
  have hbL : b ≤ L := by
    by_contra hcon
    have : (L + 1) * m ≤ b * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have habL : a + b ≤ L + 1 := by
    by_contra hcon
    have : (L + 2) * m ≤ (a + b) * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul] at this
    omega
  have haL : a ≤ L := by omega
  -- elements of the class of `w1` and `w2`
  have hmemj1 : ∀ j, w1 + j * m ∈ S := fun j => add_mul_mem' H.mmem (A0_mem H hw1) j
  have hmemj2 : ∀ j, w2 + j * m ∈ S := fun j => add_mul_mem' H.mmem (A0_mem H hw2) j
  have hLa : (L - a) * m + a * m = L * m := by rw [← Nat.add_mul, Nat.sub_add_cancel haL]
  have hLb : (L - b) * m + b * m = L * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hbL]
  have hLr1 : L * m + r1 ∈ S := by
    have := hmemj1 (L - a)
    rwa [show w1 + (L - a) * m = L * m + r1 by omega] at this
  have hLr2 : L * m + r2 ∈ S := by
    have := hmemj2 (L - b)
    rwa [show w2 + (L - b) * m = L * m + r2 by omega] at this
  -- the elements below `L * m`
  let F0 := (Finset.range L).image (fun k => k * m)
  let F1 := (Finset.range (L - a)).image (fun j => w1 + j * m)
  let F2 := (Finset.range (L - b)).image (fun j => w2 + j * m)
  have mod0 : ∀ x ∈ F0, x % m = 0 := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.mul_mod_left k m
  have mod1 : ∀ x ∈ F1, x % m = r1 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.add_mul_mod_self_right w1 j m
  have mod2 : ∀ x ∈ F2, x % m = r2 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.add_mul_mod_self_right w2 j m
  have cF0 : F0.card = L :=
    (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right H.mpos h)).trans
      (Finset.card_range L)
  have cF1 : F1.card = L - a :=
    (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right H.mpos
      (Nat.add_left_cancel h))).trans (Finset.card_range _)
  have cF2 : F2.card = L - b :=
    (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right H.mpos
      (Nat.add_left_cancel h))).trans (Finset.card_range _)
  have d12 : Disjoint F1 F2 := Finset.disjoint_left.2 fun x hx1 hx2 => by
    have := mod1 x hx1
    have := mod2 x hx2
    omega
  have d0 : Disjoint F0 (F1 ∪ F2) := Finset.disjoint_left.2 fun x hx0 hx12 => by
    have := mod0 x hx0
    rcases Finset.mem_union.1 hx12 with h | h
    · have := mod1 x h
      omega
    · have := mod2 x h
      omega
  let F := F0 ∪ (F1 ∪ F2)
  have cF' : F.card = F0.card + (F1.card + F2.card) :=
    (Finset.card_union_of_disjoint d0).trans (congrArg _ (Finset.card_union_of_disjoint d12))
  have cF : F.card + a + b = 3 * L := by
    rw [cF', cF0, cF1, cF2]
    omega
  let Flow := (Finset.range (L * m)).filter (· ∈ S)
  have memFlow : ∀ x, x ∈ Flow ↔ x ∈ Finset.range (L * m) ∧ x ∈ S := fun x => Finset.mem_filter
  have hFsub : F ⊆ Flow := by
    intro x hx
    rw [memFlow, Finset.mem_range]
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_range] at hk
      have : (k + 1) * m ≤ L * m := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, Nat.one_mul] at this
      exact ⟨by have := H.mpos; omega, mul_mem' H.mmem k⟩
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_range] at hj
        have : (a + j + 1) * m ≤ L * m := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
        exact ⟨by omega, hmemj1 j⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_range] at hj
        have : (b + j + 1) * m ≤ L * m := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
        exact ⟨by omega, hmemj2 j⟩
  -- the elements in the last interval
  let T := (Finset.Ico (L * m) c).filter (· ∈ S)
  have memT : ∀ x, x ∈ T ↔ x ∈ Finset.Ico (L * m) c ∧ x ∈ S := fun x => Finset.mem_filter
  have hLmT : L * m ∈ T := by
    rw [memT, Finset.mem_Ico]
    exact ⟨⟨le_rfl, by omega⟩, mul_mem' H.mmem L⟩
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨_, hLmT⟩
  have hdisj : Disjoint Flow T := Finset.disjoint_left.2 fun x hx1 hx2 => by
    rw [memFlow, Finset.mem_range] at hx1
    rw [memT, Finset.mem_Ico] at hx2
    omega
  have hn : Flow.card + T.card ≤ sporadicCount S := by
    rw [← Finset.card_union_of_disjoint hdisj]
    unfold sporadicCount
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.1 hx with h | h
    · rw [memFlow, Finset.mem_range] at h
      exact ⟨by omega, h.2⟩
    · rw [memT, Finset.mem_Ico] at h
      exact ⟨h.1.2, h.2⟩
  have hlow : F.card ≤ Flow.card := Finset.card_le_card hFsub
  -- the case analysis of Sammartano's Theorem 18
  rcases Nat.lt_or_ge (a + b) (L + 1) with habL' | habL'
  · -- `a + b ≤ L`
    rcases Nat.lt_or_ge 1 T.card with hT2 | hT2
    · exact arith_main c m e (sporadicCount S) L (by omega) h2e (by omega)
    · have hT : T.card = 1 := by omega
      have hcr : ∀ r, r ≠ 0 → L * m + r ∈ S → c ≤ L * m + r := by
        intro r hr0 hrS
        by_contra hcon
        have hmemT : L * m + r ∈ T := by
          rw [memT, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hrS⟩
        have := Finset.card_le_one.1 (by omega) _ hmemT _ hLmT
        omega
      have hc1 := hcr r1 hr10 hLr1
      have hc2 := hcr r2 hr20 hLr2
      by_cases hextra : ∃ v ∈ A0 S m c, v ≠ w1 ∧ v ≠ w2 ∧ v < L * m
      · obtain ⟨v, hv, hv1, hv2, hvL⟩ := hextra
        have hvF : v ∉ F := by
          intro hvF
          rcases Finset.mem_union.1 hvF with h | h
          · exact A0_mod_ne_zero H hv (mod0 v h)
          · rcases Finset.mem_union.1 h with h | h
            · exact hv1 (A0_mod_inj H hv hw1 (mod1 v h))
            · exact hv2 (A0_mod_inj H hv hw2 (mod2 v h))
        have hsub : insert v F ⊆ Flow := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | h
          · rw [memFlow, Finset.mem_range]
            exact ⟨hvL, A0_mem H hv⟩
          · exact hFsub h
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hvF] at this
        exact arith_main c m e (sporadicCount S) L (by omega) h2e (by omega)
      · push Not at hextra
        have hall : ∀ x ∈ A0 S m c, x ≠ w1 → x ≠ w2 → c ≤ x := by
          intro x hx hx1 hx2
          have hxL := hextra x hx hx1 hx2
          by_contra hcon
          have hxT : x ∈ T := by
            rw [memT, Finset.mem_Ico]
            exact ⟨⟨hxL, by omega⟩, A0_mem H hx⟩
          have hxe := Finset.card_le_one.1 (by omega) _ hxT _ hLmT
          apply A0_mod_ne_zero H hx
          rw [hxe]
          exact Nat.mul_mod_left L m
        have h17 := lemma17 H hw1 hw2 h1 h2 hall
        rcases Nat.lt_or_ge m 7 with hm7 | hm7
        · exact WilfProof.main hS (by omega)
        · exact arith_last c m e (sporadicCount S) L (by omega) hm7 hL1 (by omega) (by omega)
  · -- `a + b = L + 1`: Sammartano's Lemma 15 gives three elements in the last interval
    have habm : a * m + b * m = L * m + m := by
      rw [← Nat.add_mul, show a + b = L + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hr1c : L * m + r1 < c := by omega
    have hr2c : L * m + r2 < c := by omega
    have hT3 : 3 ≤ T.card := by
      refine three_le_card (y := L * m + r1) (z := L * m + r2) hLmT ?_ ?_ (by omega) (by omega)
        (by omega)
      · rw [memT, Finset.mem_Ico]
        exact ⟨⟨by omega, hr1c⟩, hLr1⟩
      · rw [memT, Finset.mem_Ico]
        exact ⟨⟨by omega, hr2c⟩, hLr2⟩
    exact arith_main c m e (sporadicCount S) L (by omega) h2e (by omega)

/-- Sammartano (2012), Theorem 18, restricted to `3 m < c`. -/
theorem sammartano (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (h3 : 3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor)
    (h2 : sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 2 * S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm
  have hcpos : 0 < S.conductor := by omega
  have hcmem : ∀ y, S.conductor ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨S.conductor, hcpos, hcmem _ le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  have H : Setup S m S.conductor :=
    ⟨hmpos, hmS, fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩, hcpos, hcmem⟩
  rcases Nat.lt_or_ge (S.embeddingDim + 2) m with hlt | hge
  · exact large_gap H hS h3 h2 (by omega)
  · exact small_gap H hS hge

end SammartanoWilf


open AddSubmonoid WilfNumericalSemigroupConjecture in
theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2.H1 :=
  SammartanoWilf.sammartano
