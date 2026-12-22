import CertificateSplice
import CycleWeightBridge

open SimpleGraph

namespace ZhanLongest

theorem Walk.replicate_edgeRun {V : Type} {G : SimpleGraph V} {R : V → V → ℤ → Prop}
    (hR : ∀ u v, G.Adj u v → R u v 1) {a b : V} (Q : G.Walk a b) :
    EdgeRun R a Q.support.tail (List.replicate Q.length 1) := by
  induction Q with
  | nil => trivial
  | @cons u v w hadj Q ih =>
    cases Q with
    | nil => exact ⟨hR _ _ hadj,trivial⟩
    | cons hadj' Q => exact ⟨hR _ _ hadj,ih⟩

theorem Walk.asExchangePiece {V : Type} {G : SimpleGraph V} {R : V → V → ℤ → Prop}
    (hR : ∀ u v, G.Adj u v → R u v 1) {a b : V} (Q : G.Walk a b)
    (hQ : Q.IsPath) (hne : a ≠ b) :
    ∃ p : ExchangePiece V, exchangePath R a b p ∧
      (∀ w ∈ p.weights, w = 1) ∧ p.weights.sum = (Q.length : ℤ) ∧
      ∀ z ∈ p.interior, z ∈ Q.support ∧ z ≠ a ∧ z ≠ b := by
  cases Q with
  | nil => exact (hne rfl).elim
  | @cons _ v _ huv Q =>
    let p : ExchangePiece V := ⟨Q.support.dropLast,List.replicate (Q.length+1) 1⟩
    have hl : Q.support.getLast? = some b :=
      (List.getLast?_eq_some_getLast Q.support_ne_nil).trans (congrArg some Q.getLast_support)
    have hsplit : Q.support.dropLast ++ [b] = Q.support :=
      List.dropLast_append_getLast? b (by simp [hl])
    have hverts : exchangeVertices a b p = (Walk.cons huv Q).support := by
      simp only [exchangeVertices,p,Walk.support_cons,hsplit]
    refine ⟨p,⟨hverts ▸ hQ.support_nodup,?_⟩,?_⟩
    · apply (edgeRun_iff R a _ _).mp
      simpa only [p,hsplit,Walk.support_cons,List.tail_cons,Walk.length_cons] using Walk.replicate_edgeRun hR (Walk.cons huv Q)
    · refine ⟨by simp [p],by simp [p],?_⟩
      intro z hz
      change z ∈ Q.support.dropLast at hz
      have hs := hQ.support_nodup
      rw [Walk.support_cons,← hsplit,List.nodup_cons,List.nodup_append'] at hs
      refine ⟨List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hz),?_,?_⟩
      · intro he
        exact hs.1 (List.mem_append_left _ (he ▸ hz))
      · intro he
        exact hs.2.2.2 hz (by simp [he])

end ZhanLongest
