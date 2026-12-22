import ExpandTracks
import TrackWeights

namespace ZhanLongest

theorem endPairs_close {t : ℕ} (a : Fin t) (rest : List (Fin t)) :
    endPairs true (a :: rest) = endPairs false ((a :: rest) ++ [a]) := by
  unfold endPairs
  simp only [ite_true]
  have he : (a :: rest).rotate 1 = rest ++ [a] := by rw [List.rotate_cons_succ, List.rotate_zero]
  rw [he]
  change (List.zip (a :: rest) (rest ++ [a])).map _ =
    (List.zip ((a :: rest) ++ [a]) (rest ++ [a])).map _
  have hzip : List.zip ((a :: rest) ++ [a]) (rest ++ [a]) =
      List.zip (a :: rest) (rest ++ [a]) := by
    conv_lhs => rw [← List.append_nil (rest ++ [a])]
    rw [List.zip_append (by simp)]
    simp
  rw [hzip]

theorem TourCertificate.expanded {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w)
    (ht : 2 ≤ t) (T : TourCertificate t) (hT : T.Valid ends) :
    ∃ (a : Fin t) (W : ExpandedRoute X a a T.sites T.tracks),
      W.prefixVertices.Nodup ∧ 2 ≤ W.weights.length := by
  have hlen : T.sites.length = t := hT.1.length_eq.trans List.length_finRange
  have hsites : T.sites.Nodup := hT.1.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨a,rest,hr⟩ : ∃ a rest, T.sites = a :: rest := by
    cases he : T.sites with
    | nil => rw [he] at hlen; simp at hlen; omega
    | cons a rest => exact ⟨a,rest,rfl⟩
  have hpair : T.tracks.map ends = endPairs false (a :: (rest ++ [a])) := by
    rw [hT.2.2,hr,endPairs_close]
    rfl
  obtain ⟨b,R,hb⟩ := SiteRoute.exists_from_pairs a (rest ++ [a]) T.tracks hpair
  have hba : b = a := by
    have he : a :: (rest ++ [a]) = (a :: rest) ++ [a] := rfl
    rw [he, List.getLast?_concat, Option.some.injEq] at hb
    exact hb.symm
  subst b
  obtain ⟨S,hS,hW⟩ := R.expand X hsymm
  have hST : S = T.sites := by
    apply List.append_cancel_right (bs := [a])
    rw [← hS,hr]
    rfl
  subst S
  obtain ⟨W,hWn⟩ := hW hsites hT.2.1
  refine ⟨a,W,hWn,?_⟩
  have htrackLen : T.tracks.length = t := by
    have he := congrArg List.length hT.2.2
    simp only [endPairs,List.length_map,ite_true,List.length_zip,List.length_rotate,min_self] at he
    omega
  have hsum : T.tracks.length ≤ (T.tracks.map fun i => (X.piece i).weights.length).sum := by
    induction T.tracks with
    | nil => simp
    | cons i l ih =>
      have hi := piece_weights_pos (X.path i)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  rw [W.weight_count]
  omega

theorem TourCertificate.weight_le {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w) (ht : 2 ≤ t)
    (c : ℤ) (hbound : ∀ vs ws, 2 ≤ ws.length → vs.head? = vs.getLast? →
      vs.dropLast.Nodup → exchangeEdgeChain G vs ws → ws.sum ≤ c)
    (T : TourCertificate t) (hT : T.Valid ends) :
    trackWeight (fun i => (X.piece i).weights.sum) T.tracks ≤ c := by
  obtain ⟨a,W,hnodup,hlen⟩ := T.expanded X hsymm ht hT
  have hb := hbound (W.prefixVertices ++ [X.site a]) W.weights hlen
    (by rw [W.start,List.getLast?_concat]) (by simpa using hnodup) W.chain
  rw [W.weight_sum] at hb
  exact hb

end ZhanLongest
