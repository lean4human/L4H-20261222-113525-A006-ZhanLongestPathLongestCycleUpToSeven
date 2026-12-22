import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

namespace ZhanLongest

def unorderedEnds {t : ℕ} (a b : Fin t) : Fin t × Fin t :=
  (min a b, max a b)

def endPairs {t : ℕ} (closed : Bool) (sites : List (Fin t)) : List (Fin t × Fin t) :=
  (sites.zip (if closed then sites.rotate 1 else sites.drop 1)).map fun p =>
    unorderedEnds p.1 p.2

def canonicalEnds {t : ℕ} (blue : List (Fin t)) (i : Fin (2*t)) : Fin t × Fin t :=
  ((endPairs true (List.finRange t) ++ endPairs true blue)[i.val]?).getD (⟨i.val / 2, by have := i.isLt; omega⟩, ⟨i.val / 2, by have := i.isLt; omega⟩)

structure TourCertificate (t : ℕ) where
  sites : List (Fin t)
  tracks : List (Fin (2*t))
  deriving DecidableEq

def TourCertificate.Valid {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t)
    (T : TourCertificate t) : Prop :=
  T.sites.Perm (List.finRange t) ∧ T.tracks.Nodup ∧
    T.tracks.map ends = endPairs true T.sites

instance {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) (T : TourCertificate t) :
    Decidable (T.Valid ends) := by
  unfold TourCertificate.Valid
  infer_instance

def incident {t : ℕ} (a b : Fin t × Fin t) : Prop :=
  a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2

instance {t : ℕ} (a b : Fin t × Fin t) : Decidable (incident a b) := by
  unfold incident
  infer_instance

structure DisjointExchangeCertificate (t : ℕ) where
  firstPath : List (Fin t)
  secondPath : List (Fin t)

def joins {t : ℕ} (a b : Fin t) (p : List (Fin t)) : Prop :=
  (p.head? = some a ∧ p.getLast? = some b) ∨
  (p.head? = some b ∧ p.getLast? = some a)

instance {t : ℕ} (a b : Fin t) (p : List (Fin t)) : Decidable (joins a b p) := by
  unfold joins
  infer_instance

def DisjointExchangeCertificate.Valid {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t)
    (i j : Fin (2*t)) (R : DisjointExchangeCertificate t) : Prop :=
  let a := ends i
  let b := ends j
  let remaining := ((List.finRange (2*t)).erase i |>.erase j).map ends
  R.firstPath.Perm (List.finRange t) ∧ R.secondPath.Perm (List.finRange t) ∧
    (joins a.1 b.1 R.firstPath ∧ joins a.2 b.2 R.secondPath ∨
      joins a.1 b.2 R.firstPath ∧ joins a.2 b.1 R.secondPath) ∧
    (endPairs false R.firstPath ++ endPairs false R.secondPath).Perm remaining

instance {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) (i j : Fin (2*t))
    (R : DisjointExchangeCertificate t) : Decidable (R.Valid ends i j) := by
  unfold DisjointExchangeCertificate.Valid
  infer_instance

structure SplitCertificate (t : ℕ) where
  family : List (Fin (2*t))
  cover : TourCertificate t
  coverUsesFamily : Bool
  incidentTours : List (TourCertificate t × TourCertificate t)
  paths : List (DisjointExchangeCertificate t)

structure OrderCertificate (t g : ℕ) where
  blue : List (Fin t)
  groups : Fin (2*t) → Fin g
  sides : Fin (2*t) → Bool
  tours : List (TourCertificate t)
  paths : List (DisjointExchangeCertificate t)
  split : Option (SplitCertificate t)

def OrderCertificate.ends {t g : ℕ} (C : OrderCertificate t g) := canonicalEnds C.blue

def OrderCertificate.selected {t g : ℕ} (C : OrderCertificate t g) (pick : Fin g → Bool) :
    List (Fin (2*t)) := (List.finRange (2*t)).filter fun i => C.sides i == pick (C.groups i)

def OrderCertificate.opposite {t g : ℕ} (C : OrderCertificate t g) (i j : Fin (2*t)) : Prop :=
  C.groups i = C.groups j ∧ C.sides i ≠ C.sides j

instance {t g : ℕ} (C : OrderCertificate t g) (i j : Fin (2*t)) :
    Decidable (C.opposite i j) := by
  unfold OrderCertificate.opposite
  infer_instance

def OrderCertificate.residual {t g : ℕ} (C : OrderCertificate t g) (i : Fin (2*t)) : Prop :=
  match C.split with
  | none => True
  | some S => (decide (i ∈ S.family) : Bool) != S.coverUsesFamily

instance {t g : ℕ} (C : OrderCertificate t g) (i : Fin (2*t)) :
    Decidable (C.residual i) := by
  unfold OrderCertificate.residual
  split <;> infer_instance

def OrderCertificate.ToursValid {t g : ℕ} (C : OrderCertificate t g) : Prop :=
  (∀ T ∈ C.tours, T.Valid C.ends) ∧
  ∀ pick : Fin g → Bool, ∃ T ∈ C.tours, T.tracks.Perm (C.selected pick)

instance {t g : ℕ} (C : OrderCertificate t g) : Decidable C.ToursValid := by
  unfold OrderCertificate.ToursValid
  infer_instance

def OrderCertificate.parallelPair {t g : ℕ} (C : OrderCertificate t g)
    (j k : Fin (2*t)) (a : Fin t × Fin t) : Prop :=
  C.ends j = a ∧ C.ends k = a ∧ C.opposite j k ∧
  ∀ l : Fin (2*t), C.groups l = C.groups j → l = j ∨ l = k

instance {t g : ℕ} (C : OrderCertificate t g) (j k : Fin (2*t)) (a : Fin t × Fin t) :
    Decidable (C.parallelPair j k a) := by
  unfold OrderCertificate.parallelPair
  infer_instance

def OrderCertificate.hasCleanCopy {t g : ℕ} (C : OrderCertificate t g)
    (i j : Fin (2*t)) (a : Fin t × Fin t) : Prop :=
  (∃ l : Fin (2*t), l ≠ i ∧ l ≠ j ∧ C.ends l = a ∧ C.groups l = C.groups i) ∨
  (∃ l r : Fin (2*t), l ≠ i ∧ l ≠ j ∧ r ≠ i ∧ r ≠ j ∧ C.parallelPair l r a)

instance {t g : ℕ} (C : OrderCertificate t g) (i j : Fin (2*t)) (a : Fin t × Fin t) :
    Decidable (C.hasCleanCopy i j a) := by
  unfold OrderCertificate.hasCleanCopy
  infer_instance

def OrderCertificate.OrdinaryValid {t g : ℕ} (C : OrderCertificate t g) : Prop :=
  ∀ i j : Fin (2*t), C.opposite i j → C.sides i = false → C.residual i → C.residual j →
    ¬ incident (C.ends i) (C.ends j) →
      ∃ R ∈ C.paths, R.Valid C.ends i j ∧
        ∀ a ∈ endPairs false R.firstPath ++ endPairs false R.secondPath, C.hasCleanCopy i j a

instance {t g : ℕ} (C : OrderCertificate t g) : Decidable C.OrdinaryValid := by
  unfold OrderCertificate.OrdinaryValid
  infer_instance

def splitIncidentValid {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t)
    (i j : Fin (2*t)) (U : TourCertificate t × TourCertificate t) : Prop :=
  U.1.Valid ends ∧ U.2.Valid ends ∧
    (U.1.tracks ++ U.2.tracks).Perm (List.finRange (2*t)) ∧
    i ∈ U.1.tracks ∧ j ∈ U.2.tracks

instance {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) (i j : Fin (2*t))
    (U : TourCertificate t × TourCertificate t) : Decidable (splitIncidentValid ends i j U) := by
  unfold splitIncidentValid
  infer_instance

def splitPairValid {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t)
    (S : SplitCertificate t) (i j : Fin (2*t)) : Prop :=
  (incident (ends i) (ends j) → ∃ U ∈ S.incidentTours, splitIncidentValid ends i j U) ∧
  (¬ incident (ends i) (ends j) → ∃ R ∈ S.paths, R.Valid ends i j)

instance {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) (S : SplitCertificate t)
    (i j : Fin (2*t)) : Decidable (splitPairValid ends S i j) := by
  unfold splitPairValid
  infer_instance

def splitValid {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) (S : SplitCertificate t) : Prop :=
  S.cover.Valid ends ∧
    (∀ i : Fin (2*t), (decide (i ∈ S.family) : Bool) = S.coverUsesFamily → i ∈ S.cover.tracks) ∧
    ∀ i j : Fin (2*t), i ∈ S.family → j ∉ S.family → splitPairValid ends S i j

instance {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) (S : SplitCertificate t) :
    Decidable (splitValid ends S) := by
  unfold splitValid
  refine @instDecidableAnd _ _ (inferInstance : Decidable (S.cover.Valid ends)) ?_
  refine @instDecidableAnd _ _ ?_ ?_
  · exact Fintype.decidableForallFintype
  · exact Fintype.decidableForallFintype

def OrderCertificate.SplitValid {t g : ℕ} (C : OrderCertificate t g) : Prop :=
  match C.split with
  | none => True
  | some S => splitValid C.ends S

instance {t g : ℕ} (C : OrderCertificate t g) : Decidable C.SplitValid := by
  unfold OrderCertificate.SplitValid
  split <;> infer_instance

end ZhanLongest
