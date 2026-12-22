import ExchangeCertificates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith

open Finset

namespace ZhanLongest

def trackWeight {t : ℕ} (weight : Fin (2*t) → ℤ) (tracks : List (Fin (2*t))) : ℤ :=
  (tracks.map weight).sum

theorem trackWeight_perm {t : ℕ} (weight : Fin (2*t) → ℤ)
    {A B : List (Fin (2*t))} (h : A.Perm B) : trackWeight weight A = trackWeight weight B :=
  (h.map weight).sum_eq

@[simp] theorem trackWeight_append {t : ℕ} (weight : Fin (2*t) → ℤ)
    (A B : List (Fin (2*t))) :
    trackWeight weight (A ++ B) = trackWeight weight A + trackWeight weight B := by
  simp [trackWeight]

theorem trackWeight_eq_sum {t : ℕ} (weight : Fin (2*t) → ℤ)
    {A : List (Fin (2*t))} (hA : A.Nodup) :
    trackWeight weight A = ∑ i ∈ A.toFinset, weight i := by
  induction A with
  | nil => simp [trackWeight]
  | cons i A ih =>
    obtain ⟨hi,hA⟩ := List.nodup_cons.mp hA
    simp [trackWeight, sum_insert, hi, ← ih hA]

theorem selected_complement_perm {t g : ℕ} (C : OrderCertificate t g) (pick : Fin g → Bool) :
    ((C.selected pick) ++ C.selected (fun j => !pick j)).Perm (List.finRange (2*t)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · rw [List.nodup_append']
    refine ⟨(List.nodup_finRange _).filter _, (List.nodup_finRange _).filter _, ?_⟩
    intro i hi hj
    have h₁ := (List.mem_filter.mp hi).2
    have h₂ := (List.mem_filter.mp hj).2
    cases hs : C.sides i <;> cases hp : pick (C.groups i) <;> simp_all
  · exact List.nodup_finRange _
  · ext i
    simp only [List.mem_toFinset, List.mem_append, OrderCertificate.selected, List.mem_filter,
      List.mem_finRange, true_and]
    cases C.sides i <;> cases pick (C.groups i) <;> simp

theorem complementary_weights {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {weight : Fin (2*t) → ℤ} {c : ℤ}
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (hmax : ∀ T : TourCertificate t, T.Valid ends → trackWeight weight T.tracks ≤ c)
    {U V : TourCertificate t} (hU : U.Valid ends) (hV : V.Valid ends)
    (hcomp : (U.tracks ++ V.tracks).Perm (List.finRange (2*t))) :
    trackWeight weight U.tracks = c ∧ trackWeight weight V.tracks = c := by
  have he := trackWeight_perm weight hcomp
  rw [trackWeight_append, hweight] at he
  have hu := hmax U hU
  have hv := hmax V hV
  omega

theorem selected_weight {t g : ℕ} (C : OrderCertificate t g) (hC : C.ToursValid)
    {weight : Fin (2*t) → ℤ} {c : ℤ}
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (hmax : ∀ T : TourCertificate t, T.Valid C.ends → trackWeight weight T.tracks ≤ c)
    (pick : Fin g → Bool) : trackWeight weight (C.selected pick) = c := by
  obtain ⟨U,hUm,hU⟩ := hC.2 pick
  obtain ⟨V,hVm,hV⟩ := hC.2 (fun i => !pick i)
  have hperm := (hU.append hV).trans (selected_complement_perm C pick)
  rw [← trackWeight_perm weight hU]
  exact (complementary_weights hweight hmax (hC.1 U hUm) (hC.1 V hVm) hperm).1

theorem no_covering_tour {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {weight : Fin (2*t) → ℤ} {c : ℤ} {occupied : Set (Fin (2*t))}
    (ht : (t : ℤ) < c)
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (hmax : ∀ T : TourCertificate t, T.Valid ends → trackWeight weight T.tracks ≤ c)
    (hunoccupied : ∀ i, i ∉ occupied → weight i ≤ 1)
    (T : TourCertificate t) (hT : T.Valid ends) :
    ¬ ∀ i ∈ occupied, i ∈ T.tracks := by
  classical
  intro hcover
  let remaining := (Finset.univ : Finset (Fin (2*t))) \ T.tracks.toFinset
  have hn := hT.2.1
  have hsize : T.tracks.length = t := by
    have hlen := hT.1.length_eq
    have he := congrArg List.length hT.2.2
    unfold endPairs at he
    simp only [List.length_map, List.length_zip, ite_true, List.length_rotate, min_self,
      List.length_finRange] at he hlen
    exact he.trans hlen
  have hcard : remaining.card = t := by
    dsimp [remaining]
    rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hn, hsize]
    omega
  have hrest : ∑ i ∈ remaining, weight i ≤ (t : ℤ) := by
    calc
      _ ≤ ∑ _i ∈ remaining, (1 : ℤ) := by
        apply sum_le_sum
        intro i h
        apply hunoccupied
        intro hi
        exact (mem_sdiff.mp h).2 (List.mem_toFinset.mpr (hcover i hi))
      _ = _ := by simp [hcard]
  rw [trackWeight_eq_sum weight (List.nodup_finRange _), List.toFinset_finRange] at hweight
  have hsplit : (∑ i ∈ remaining, weight i) + (∑ i ∈ T.tracks.toFinset, weight i) = 2*c := by
    rw [sum_sdiff (Finset.subset_univ _)]
    exact hweight
  have hv := hmax T hT
  rw [trackWeight_eq_sum weight hn] at hv
  omega

end ZhanLongest
