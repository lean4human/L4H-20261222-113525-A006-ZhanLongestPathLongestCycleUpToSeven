import RelabelGeometry
import Mathlib.GroupTheory.Perm.Fin

namespace ZhanLongest

def dihedral {t : ℕ} [NeZero t] (a : Fin t) (b : Bool) : Equiv.Perm (Fin t) :=
  if b then Equiv.addLeft a else Equiv.subLeft a

def certRel {t g : ℕ} [NeZero t] (C : OrderCertificate t g) (σ : Equiv.Perm (Fin t)) : Prop :=
  ∃ a : Fin t, ∃ b : Bool,
    ((List.finRange (2*t)).map (mapEnds (dihedral a b) ∘ C.ends)).Perm
      ((List.finRange (2*t)).map (canonicalEnds (List.ofFn σ)))

instance {t g : ℕ} [NeZero t] (C : OrderCertificate t g) (σ : Equiv.Perm (Fin t)) :
    Decidable (certRel C σ) := by
  unfold certRel
  infer_instance

def covered2 (σ : Equiv.Perm (Fin 2)) : Prop :=
    certRel order01 σ

instance (σ : Equiv.Perm (Fin 2)) : Decidable (covered2 σ) := by
  unfold covered2
  infer_instance

def covered3 (σ : Equiv.Perm (Fin 3)) : Prop :=
    certRel order012 σ

instance (σ : Equiv.Perm (Fin 3)) : Decidable (covered3 σ) := by
  unfold covered3
  infer_instance

def covered4 (σ : Equiv.Perm (Fin 4)) : Prop :=
    certRel order0123 σ ∨
    certRel order0132 σ

instance (σ : Equiv.Perm (Fin 4)) : Decidable (covered4 σ) := by
  unfold covered4
  infer_instance

def covered5 (σ : Equiv.Perm (Fin 5)) : Prop :=
    certRel order01234 σ ∨
    certRel order01243 σ ∨
    certRel order01342 σ ∨
    certRel order02413 σ

instance (σ : Equiv.Perm (Fin 5)) : Decidable (covered5 σ) := by
  unfold covered5
  infer_instance

def covered6 (σ : Equiv.Perm (Fin 6)) : Prop :=
    certRel order012345 σ ∨
    certRel order012354 σ ∨
    certRel order012453 σ ∨
    certRel order012543 σ ∨
    certRel order013254 σ ∨
    certRel order013524 σ ∨
    certRel order013542 σ ∨
    certRel order014253 σ ∨
    certRel order014352 σ ∨
    certRel order014523 σ ∨
    certRel order015342 σ ∨
    certRel order024153 σ

instance (σ : Equiv.Perm (Fin 6)) : Decidable (covered6 σ) := by
  unfold covered6
  infer_instance

end ZhanLongest
