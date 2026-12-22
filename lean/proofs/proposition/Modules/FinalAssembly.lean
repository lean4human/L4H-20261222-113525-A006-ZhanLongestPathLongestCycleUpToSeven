import Target
import GeometryContext
import Cover2
import Cover3
import Cover4
import Cover5_0
import Cover5_1
import Cover5_2
import Cover5_3
import Cover5_4
import Cover6_0
import Cover6_1
import Cover6_2
import Cover6_3
import Cover6_4
import Cover6_5

namespace ZhanLongest

theorem cover5 (σ : Equiv.Perm (Fin 5)) : covered5 σ := by
  obtain ⟨⟨a,τ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  fin_cases a
  · exact cover5_0 τ
  · exact cover5_1 τ
  · exact cover5_2 τ
  · exact cover5_3 τ
  · exact cover5_4 τ

theorem cover6 (σ : Equiv.Perm (Fin 6)) : covered6 σ := by
  obtain ⟨⟨a,τ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  obtain ⟨⟨b,υ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective τ
  fin_cases a
  · fin_cases b
    · exact cover6_0_0 υ
    · exact cover6_0_1 υ
    · exact cover6_0_2 υ
    · exact cover6_0_3 υ
    · exact cover6_0_4 υ
  · fin_cases b
    · exact cover6_1_0 υ
    · exact cover6_1_1 υ
    · exact cover6_1_2 υ
    · exact cover6_1_3 υ
    · exact cover6_1_4 υ
  · fin_cases b
    · exact cover6_2_0 υ
    · exact cover6_2_1 υ
    · exact cover6_2_2 υ
    · exact cover6_2_3 υ
    · exact cover6_2_4 υ
  · fin_cases b
    · exact cover6_3_0 υ
    · exact cover6_3_1 υ
    · exact cover6_3_2 υ
    · exact cover6_3_3 υ
    · exact cover6_3_4 υ
  · fin_cases b
    · exact cover6_4_0 υ
    · exact cover6_4_1 υ
    · exact cover6_4_2 υ
    · exact cover6_4_3 υ
    · exact cover6_4_4 υ
  · fin_cases b
    · exact cover6_5_0 υ
    · exact cover6_5_1 υ
    · exact cover6_5_2 υ
    · exact cover6_5_3 υ
    · exact cover6_5_4 υ

theorem finite_geometry_contradiction {V : Type} {t : ℕ}
    {G : SimpleGraph V} {R : V → V → ℤ → Prop} {c : ℤ}
    {σ : Equiv.Perm (Fin t)} {X : TrackGeometry R (canonicalEnds (List.ofFn σ))}
    (E : GeometryContext G R c X) (ht : 2 ≤ t) (ht' : t ≤ 6) : False := by
  interval_cases t
  · have h := cover2 σ
    unfold covered2 at h
    exact E.from_certificate (by decide) order01 order01_tours order01_parallel order01_ordinary order01_split h
  · have h := cover3 σ
    unfold covered3 at h
    exact E.from_certificate (by decide) order012 order012_tours order012_parallel order012_ordinary order012_split h
  · have h := cover4 σ
    unfold covered4 at h
    rcases h with h | h
    · exact E.from_certificate (by decide) order0123 order0123_tours order0123_parallel order0123_ordinary order0123_split h
    · exact E.from_certificate (by decide) order0132 order0132_tours order0132_parallel order0132_ordinary order0132_split h
  · have h := cover5 σ
    unfold covered5 at h
    rcases h with h | h | h | h
    · exact E.from_certificate (by decide) order01234 order01234_tours order01234_parallel order01234_ordinary order01234_split h
    · exact E.from_certificate (by decide) order01243 order01243_tours order01243_parallel order01243_ordinary order01243_split h
    · exact E.from_certificate (by decide) order01342 order01342_tours order01342_parallel order01342_ordinary order01342_split h
    · exact E.from_certificate (by decide) order02413 order02413_tours order02413_parallel order02413_ordinary order02413_split h
  · have h := cover6 σ
    unfold covered6 at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h
    · exact E.from_certificate (by decide) order012345 order012345_tours order012345_parallel order012345_ordinary order012345_split h
    · exact E.from_certificate (by decide) order012354 order012354_tours order012354_parallel order012354_ordinary order012354_split h
    · exact E.from_certificate (by decide) order012453 order012453_tours order012453_parallel order012453_ordinary order012453_split h
    · exact E.from_certificate (by decide) order012543 order012543_tours order012543_parallel order012543_ordinary order012543_split h
    · exact E.from_certificate (by decide) order013254 order013254_tours order013254_parallel order013254_ordinary order013254_split h
    · exact E.from_certificate (by decide) order013524 order013524_tours order013524_parallel order013524_ordinary order013524_split h
    · exact E.from_certificate (by decide) order013542 order013542_tours order013542_parallel order013542_ordinary order013542_split h
    · exact E.from_certificate (by decide) order014253 order014253_tours order014253_parallel order014253_ordinary order014253_split h
    · exact E.from_certificate (by decide) order014352 order014352_tours order014352_parallel order014352_ordinary order014352_split h
    · exact E.from_certificate (by decide) order014523 order014523_tours order014523_parallel order014523_ordinary order014523_split h
    · exact E.from_certificate (by decide) order015342 order015342_tours order015342_parallel order015342_ordinary order015342_split h
    · exact E.from_certificate (by decide) order024153 order024153_tours order024153_parallel order024153_ordinary order024153_split h

end ZhanLongest
