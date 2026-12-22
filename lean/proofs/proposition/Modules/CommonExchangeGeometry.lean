import CutTour
import RouteSelection

open SimpleGraph

namespace ZhanLongest

def InteriorSupported {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (labels : List (Fin (2*t))) (p : ExchangePiece V) : Prop :=
  ∀ z ∈ p.interior, (∃ s, X.site s = z) ∨
    (∃ i ∈ labels, z ∈ (X.piece i).interior)

theorem ExchangePiece.mem_vertices_iff {V : Type} {a b z : V} {p : ExchangePiece V} :
    z ∈ exchangeVertices a b p ↔ z = a ∨ z = b ∨ z ∈ p.interior := by
  simp only [exchangeVertices,List.mem_cons,List.mem_append]
  tauto

private theorem remainder_path {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w)
    (T : TourCertificate t) (hT : T.Valid ends)
    (i : Fin (2*t)) (hi : i ∈ T.tracks) {s : Fin t}
    (hs : s = (ends i).1 ∨ s = (ends i).2) {x : V} (hx : x ∈ (X.piece i).interior) :
    ∃ A B : ExchangePiece V,
      exchangePath G (X.site s) x A ∧ exchangePath G x (X.site s) B ∧
      A.weights.sum + B.weights.sum = trackWeight (fun j => (X.piece j).weights.sum) T.tracks ∧
      (∀ z ∈ A.interior, z ∈ (X.piece i).interior) ∧
      InteriorSupported X T.tracks B := by
  obtain ⟨u,v,D,he,hD,hwt,hDint⟩ := T.cut X hsymm hT i hi
  have hu_ne_v : u ≠ v := by
    intro h
    subst v
    exact (List.nodup_cons.mp hD.1).1 (by simp)
  have hs' : s = u ∨ s = v := by
    have hp : unorderedEnds u v = ((ends i).1,(ends i).2) := he.trans (Prod.eta _).symm
    rcases unorderedEnds_eq_or hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [← h₁,← h₂] at hs
      exact hs
    · rw [← h₁,← h₂] at hs
      exact hs.symm
  wlog hsu : s = u generalizing u v D
  · have hsv : s = v := hs'.resolve_left hsu
    let Dr : ExchangePiece V := ⟨D.interior.reverse,D.weights.reverse⟩
    apply this v u Dr (by rw [unorderedEnds_comm]; exact he)
      (reverse_piece_path hsymm _ _ D hD)
    · simpa [Dr,List.sum_reverse] using hwt
    · intro z hz
      exact hDint z (List.mem_reverse.mp hz)
    · exact hu_ne_v.symm
    · exact Or.inl hsv
    · exact hsv
  subst s
  obtain ⟨I,hI,hIm,hIw,_⟩ := X.oriented hsymm i he
  obtain ⟨A,F,hsplit,hw,hA,hF⟩ := weighted_piece_split hI ((hIm x).mpr hx)
  have hmeet : exchangeMeetOnly (exchangeVertices x (X.site v) F)
      (exchangeVertices (X.site v) (X.site u) D) (X.site v) := by
    intro z hz hdz
    have hzq := weighted_piece_suffix_sub (a := X.site u) hsplit z hz
    rw [ExchangePiece.mem_vertices_iff] at hzq hdz
    rcases hzq with hzu | hzv | hzi
    · have hzuF : X.site u ∈ exchangeVertices x (X.site v) F := hzu ▸ hz
      have hcheck := hI.1
      rw [exchangeVertices,hsplit] at hcheck
      exact ((List.nodup_cons.mp hcheck).1 (by
        have hf : x :: (F.interior ++ [X.site v]) ⊆
            A.interior ++ x :: F.interior ++ [X.site v] := by simp [List.append_assoc,List.cons_append]
        exact hf hzuF)).elim
    · exact hzv
    · have hm := (hIm z).mp hzi
      rcases hdz with hzv | hzu | hd
      · exact hzv
      · exact (X.avoids_sites i u (hzu ▸ hm)).elim
      · rcases hDint z hd with ⟨s,hs⟩ | ⟨j,_,hj,hjz⟩
        · exact (X.avoids_sites i s (hs ▸ hm)).elim
        · exact (X.disjoint_interiors i j hj.symm hm hjz).elim
  let B : ExchangePiece V := ⟨F.interior ++ X.site v :: D.interior, F.weights ++ D.weights⟩
  refine ⟨A,B,hA,weighted_piece_append hF hD hmeet,?_,?_,?_⟩
  · have hsums : I.weights.sum = A.weights.sum + F.weights.sum := by rw [hw,List.sum_append]
    change A.weights.sum + (F.weights ++ D.weights).sum = _
    rw [List.sum_append]
    omega
  · intro z hz
    apply (hIm z).mp
    rw [hsplit]
    exact List.mem_append_left _ hz
  · intro z hz
    change z ∈ F.interior ++ X.site v :: D.interior at hz
    rcases List.mem_append.mp hz with hf | hz
    · refine Or.inr ⟨i,hi,(hIm z).mp ?_⟩
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons.mpr (Or.inr hf))
    · rcases List.mem_cons.mp hz with hv | hz
      · exact Or.inl ⟨v,hv.symm⟩
      · rcases hDint z hz with ⟨s,hs⟩ | ⟨j,hj,_,hjz⟩
        · exact Or.inl ⟨s,hs⟩
        · exact Or.inr ⟨j,hj,hjz⟩

def TrackInterior {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends) (i : Fin (2*t)) : Set V :=
  {z | z ∈ (X.piece i).interior}

def AvoidsSites {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends) (p : ExchangePiece V) : Prop :=
  ∀ z ∈ p.interior, ∀ s, X.site s ≠ z

private theorem short_meets_remainder {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    {i j : Fin (2*t)} (hij : i ≠ j) {s : Fin t} {x y : V}
    (hx : x ∈ TrackInterior X i) (hy : y ∈ TrackInterior X j)
    {A B : ExchangePiece V} {labels : List (Fin (2*t))}
    (hA : ∀ z ∈ A.interior, z ∈ TrackInterior X i)
    (hB : InteriorSupported X labels B) (hnot : i ∉ labels) :
    exchangeMeetOnly (exchangeVertices (X.site s) x A) (exchangeVertices y (X.site s) B) (X.site s) := by
  intro z hzA hzB
  rw [ExchangePiece.mem_vertices_iff] at hzA hzB
  rcases hzA with ha | ha | ha
  · exact ha
  · have hzi : z ∈ TrackInterior X i := ha ▸ hx
    rcases hzB with hyz | hsz | hBz
    · exact (X.disjoint_interiors i j hij hzi (hyz ▸ hy)).elim
    · exact hsz
    · rcases hB z hBz with ⟨s',he⟩ | ⟨k,hk,hz⟩
      · exact (X.avoids_sites i s' (he ▸ hzi)).elim
      · exact (X.disjoint_interiors i k (fun h => hnot (h ▸ hk)) hzi hz).elim
  · have hzi := hA z ha
    rcases hzB with hyz | hsz | hBz
    · exact (X.disjoint_interiors i j hij hzi (hyz ▸ hy)).elim
    · exact hsz
    · rcases hB z hBz with ⟨s',he⟩ | ⟨k,hk,hz⟩
      · exact (X.avoids_sites i s' (he ▸ hzi)).elim
      · exact (X.disjoint_interiors i k (fun h => hnot (h ▸ hk)) hzi hz).elim

private theorem supported_piece_meets_connector {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    {j : Fin (2*t)} {s : Fin t} {x y a b : V}
    (hy : y ∈ TrackInterior X j)
    (hs : a = X.site s ∧ b = x ∨ a = x ∧ b = X.site s)
    {p Q : ExchangePiece V} {labels : List (Fin (2*t))}
    (hP : InteriorSupported X labels p) (hnot : j ∉ labels)
    (hsite : AvoidsSites X Q)
    (hclear : ∀ k ∈ labels, ∀ z ∈ Q.interior, z ∉ TrackInterior X k)
    (hcx : ∀ z ∈ Q.interior, z ≠ x) :
    exchangeMeetOnly (exchangeVertices a b p) (exchangeVertices x y Q) x := by
  intro z hzp hzQ
  have hcases : z = X.site s ∨ z = x ∨ z ∈ p.interior := by
    rw [ExchangePiece.mem_vertices_iff] at hzp
    rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa only [ha,hb] using hzp
    · rw [ha,hb] at hzp
      tauto
  rw [ExchangePiece.mem_vertices_iff] at hzQ
  rcases hzQ with hzx | hzy | hzQ
  · exact hzx
  · have hyz : z ∈ TrackInterior X j := hzy ▸ hy
    rcases hcases with hsz | hzx | hpz
    · exact (X.avoids_sites j s (hsz ▸ hyz)).elim
    · exact hzx
    · rcases hP z hpz with ⟨s',he⟩ | ⟨k,hk,hzi⟩
      · exact (X.avoids_sites j s' (he ▸ hyz)).elim
      · exact (X.disjoint_interiors j k (fun e => hnot (e ▸ hk)) hyz hzi).elim
  · rcases hcases with hsz | hzx | hpz
    · exact (hsite z hzQ s hsz.symm).elim
    · exact (hcx z hzQ hzx).elim
    · rcases hP z hpz with ⟨s',he⟩ | ⟨k,hk,hzi⟩
      · exact (hsite z hzQ s' he).elim
      · exact (hclear k hk z hzQ hzi).elim

theorem unit_connector_pos {V : Type} {G : V → V → ℤ → Prop} {x y : V}
    {Q : ExchangePiece V} (hQ : exchangePath G x y Q)
    (hones : ∀ w ∈ Q.weights, w = 1) : 0 < Q.weights.sum := by
  have hp := piece_weights_pos hQ
  have he : Q.weights = List.replicate Q.weights.length (1 : ℤ) :=
    (List.eq_replicate_iff).mpr ⟨rfl,hones⟩
  have hs := congrArg List.sum he
  rw [List.sum_replicate, nsmul_eq_mul, mul_one] at hs
  rw [hs]
  exact_mod_cast hp

theorem incident_exchange_contradiction {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w) {c : ℤ}
    (hbound : ∀ vs ws, 2 ≤ ws.length → vs.head? = vs.getLast? →
      vs.dropLast.Nodup → exchangeEdgeChain G vs ws → ws.sum ≤ c)
    {i j : Fin (2*t)} (hij : i ≠ j) (hinc : incident (ends i) (ends j))
    {U W : TourCertificate t} (hU : U.Valid ends) (hW : W.Valid ends)
    (hwU : trackWeight (fun k => (X.piece k).weights.sum) U.tracks = c)
    (hwW : trackWeight (fun k => (X.piece k).weights.sum) W.tracks = c)
    (hiU : i ∈ U.tracks) (hjW : j ∈ W.tracks) (hiW : i ∉ W.tracks) (hjU : j ∉ U.tracks)
    {x y : V} (hx : x ∈ TrackInterior X i) (hy : y ∈ TrackInterior X j)
    {Q : ExchangePiece V} (hQ : exchangePath G x y Q) (hones : ∀ w ∈ Q.weights, w = 1)
    (hsite : AvoidsSites X Q)
    (hclearU : ∀ k ∈ U.tracks, ∀ z ∈ Q.interior, z ∉ TrackInterior X k)
    (hclearW : ∀ k ∈ W.tracks, ∀ z ∈ Q.interior, z ∉ TrackInterior X k) :
    False := by
  have ex : ∃ s, (s = (ends i).1 ∨ s = (ends i).2) ∧ (s = (ends j).1 ∨ s = (ends j).2) := by
    rcases hinc with h | h | h | h
    · exact ⟨_,Or.inl rfl,Or.inl h⟩
    · exact ⟨_,Or.inl rfl,Or.inr h⟩
    · exact ⟨_,Or.inr rfl,Or.inl h⟩
    · exact ⟨_,Or.inr rfl,Or.inr h⟩
  obtain ⟨s,hsi,hsj⟩ := ex
  obtain ⟨A,R,hA,hR,hAR,hAi,hRs⟩ := remainder_path X hsymm U hU i hiU hsi hx
  obtain ⟨B,S,hB,hS,hBS,hBj,hSs⟩ := remainder_path X hsymm W hW j hjW hsj hy
  let Qr : ExchangePiece V := ⟨Q.interior.reverse,Q.weights.reverse⟩
  have hQr : exchangePath G y x Qr := reverse_piece_path hsymm _ _ _ hQ
  have hQrsite : AvoidsSites X Qr := fun z hz => hsite z (List.mem_reverse.mp hz)
  have hclearWr (k) (hk : k ∈ W.tracks) (z) (hz : z ∈ Qr.interior) :=
    hclearW k hk z (List.mem_reverse.mp hz)
  have hxc : ∀ z ∈ Q.interior, z ≠ x :=
    fun z hz h => (List.nodup_cons.mp hQ.1).1 (List.mem_append_left _ (h ▸ hz))
  have hyc : ∀ z ∈ Qr.interior, z ≠ y :=
    fun z hz h => (List.nodup_cons.mp hQr.1).1 (List.mem_append_left _ (h ▸ hz))
  have hAs : InteriorSupported X U.tracks A :=
    fun z hz => Or.inr ⟨i,hiU,hAi z hz⟩
  have hBs : InteriorSupported X W.tracks B :=
    fun z hz => Or.inr ⟨j,hjW,hBj z hz⟩
  have hAQ := supported_piece_meets_connector X (s := s) hy (Or.inl ⟨rfl,rfl⟩)
    hAs hjU hsite hclearU hxc
  have hRQ := supported_piece_meets_connector X (s := s) hy (Or.inr ⟨rfl,rfl⟩)
    hRs hjU hsite hclearU hxc
  have hBQr := supported_piece_meets_connector X (s := s) hx (Or.inl ⟨rfl,rfl⟩)
    hBs hiW hQrsite hclearWr hyc
  have hSQr := supported_piece_meets_connector X (s := s) hx (Or.inr ⟨rfl,rfl⟩)
    hSs hiW hQrsite hclearWr hyc
  have hAS := short_meets_remainder X (s := s) hij hx hy hAi hSs hiW
  have hBR := short_meets_remainder X (s := s) hij.symm hy hx hBj hRs hjU
  have hrQ (z : V) : z ∈ exchangeVertices y x Qr ↔ z ∈ exchangeVertices x y Q := by
    rw [show exchangeVertices y x Qr = (exchangeVertices x y Q).reverse from piece_vertices_reverse _ _ _,
      List.mem_reverse]
  have C₁ := exchange_three_pieces _ _ _ A Q S hA hQ hS hAQ
    (fun z hz hs => hSQr z hs ((hrQ z).mpr hz)) hAS
  have C₂ := exchange_three_pieces _ _ _ B Qr R hB hQr hR hBQr
    (fun z hz hr => hRQ z hr ((hrQ z).mp hz)) hBR
  have h₁ := hbound _ _ (by have := C₁.1; omega) C₁.2.1 C₁.2.2.1 C₁.2.2.2
  have h₂ := hbound _ _ (by have := C₂.1; omega) C₂.2.1 C₂.2.2.1 C₂.2.2.2
  simp only [List.sum_append,Qr,List.sum_reverse] at h₁ h₂
  have hp := unit_connector_pos hQ hones
  omega

end ZhanLongest
