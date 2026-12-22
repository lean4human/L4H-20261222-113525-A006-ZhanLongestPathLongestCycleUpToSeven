import ExchangeWeights

namespace ZhanLongest

theorem ordered_canonicalEnds {t : ℕ} (blue : List (Fin t)) (i : Fin (2*t)) :
    (canonicalEnds blue i).1 ≤ (canonicalEnds blue i).2 := by
  unfold canonicalEnds
  generalize hget : ((endPairs true (List.finRange t) ++ endPairs true blue)[i.val]?) = q
  cases q with
  | none => simp
  | some p =>
    change p.1 ≤ p.2
    have hm : p ∈ endPairs true (List.finRange t) ++ endPairs true blue :=
      List.mem_of_getElem? hget
    have hsort {l : List (Fin t)} (h : p ∈ endPairs true l) : p.1 ≤ p.2 := by
      obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp h
      exact (min_le_left _ _).trans (le_max_left _ _)
    exact (List.mem_append.mp hm).elim hsort hsort

theorem canonicalEnds_sorted {t : ℕ} (blue : List (Fin t)) (i : Fin (2*t)) :
    unorderedEnds (canonicalEnds blue i).1 (canonicalEnds blue i).2 = canonicalEnds blue i := by
  simp only [unorderedEnds,min_eq_left (ordered_canonicalEnds blue i),
    max_eq_right (ordered_canonicalEnds blue i),Prod.eta]

def OrderCertificate.SeparatesParallel {t g : ℕ} (C : OrderCertificate t g) : Prop :=
  ∀ i j : Fin (2*t), i ≠ j → C.ends i = C.ends j →
    C.groups i ≠ C.groups j ∨ C.sides i ≠ C.sides j

instance {t g : ℕ} (C : OrderCertificate t g) : Decidable C.SeparatesParallel := by
  unfold OrderCertificate.SeparatesParallel
  infer_instance

private theorem swap_tour {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {i j : Fin (2*t)} (he : ends i = ends j) {T : TourCertificate t} (hT : T.Valid ends) :
    (TourCertificate.mk T.sites (T.tracks.map (Equiv.swap i j))).Valid ends := by
  classical
  refine ⟨hT.1,hT.2.1.map (Equiv.swap i j).injective,?_⟩
  have hfun : ends ∘ Equiv.swap i j = ends := by
    funext k
    by_cases hi : k = i
    · subst k
      simpa using he.symm
    · by_cases hj : k = j
      · subst k
        simpa using he
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  change (T.tracks.map (Equiv.swap i j)).map ends = _
  rw [List.map_map,hfun]
  exact hT.2.2

theorem selected_pair_weight_eq {t g : ℕ} (C : OrderCertificate t g) (hC : C.ToursValid)
    (hsep : C.SeparatesParallel) {weight : Fin (2*t) → ℤ} {c : ℤ}
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (hmax : ∀ T : TourCertificate t, T.Valid C.ends → trackWeight weight T.tracks ≤ c)
    {i j : Fin (2*t)} (he : C.ends i = C.ends j) :
    weight i = weight j := by
  classical
  by_cases hij : i = j
  · exact congrArg weight hij
  let pick (g : Fin g) := if g = C.groups i then C.sides i else !C.sides j
  obtain ⟨U,hUm,hUp⟩ := hC.2 pick
  obtain ⟨W,hWm,hWp⟩ := hC.2 (fun g => !pick g)
  have hU := hC.1 U hUm
  have hW := hC.1 W hWm
  have hcomp := (hUp.append hWp).trans (selected_complement_perm C pick)
  have hUi : i ∈ U.tracks := hUp.mem_iff.mpr ((selected_contains_iff C pick i).mpr (by simp [pick]))
  have hjpick : C.sides j ≠ pick (C.groups j) := by
    by_cases hg : C.groups j = C.groups i
    · have hs := (hsep i j hij he).resolve_left (fun h => h hg.symm)
      simpa [pick,hg] using hs.symm
    · cases hs : C.sides j <;> simp [pick,hg,hs]
  have hUj : j ∉ U.tracks := fun h =>
    hjpick ((selected_contains_iff C pick j).mp (hUp.mem_iff.mp h))
  let S := Equiv.swap i j
  let U' : TourCertificate t := ⟨U.sites,U.tracks.map S⟩
  let W' : TourCertificate t := ⟨W.sites,W.tracks.map S⟩
  have hperm : (U'.tracks ++ W'.tracks).Perm (List.finRange (2*t)) := by
    change (U.tracks.map S ++ W.tracks.map S).Perm _
    rw [← List.map_append]
    refine (hcomp.map S).trans ?_
    apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_finRange _).map S.injective)
      (List.nodup_finRange _)
    ext k
    simp only [List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,iff_true]
    exact S.surjective k
  have hu := (complementary_weights hweight hmax hU hW hcomp).1
  have hu' := (complementary_weights hweight hmax (swap_tour he hU) (swap_tour he hW) hperm).1
  have hrest : (U.tracks.erase i).map S = U.tracks.erase i := by
    conv_rhs => rw [← List.map_id (U.tracks.erase i)]
    apply List.map_congr_left
    intro k hk
    obtain ⟨hki,hkU⟩ := hU.2.1.mem_erase_iff.mp hk
    exact Equiv.swap_apply_of_ne_of_ne hki (fun e => hUj (e ▸ hkU))
  have hu₁ := trackWeight_perm weight (List.perm_cons_erase hUi)
  change trackWeight weight U.tracks = weight i + trackWeight weight (U.tracks.erase i) at hu₁
  have hu₂ := trackWeight_perm weight ((List.perm_cons_erase hUi).map S)
  simp only [List.map_cons,hrest] at hu₂
  change trackWeight weight U'.tracks = weight (S i) + trackWeight weight (U.tracks.erase i) at hu₂
  rw [show S i = j by simp [S]] at hu₂
  change trackWeight weight U'.tracks = c at hu'
  omega

end ZhanLongest
