import CertCases

namespace ZhanLongest
theorem cover5_0 : ∀ σ : Equiv.Perm (Fin 4),
    covered5 (Equiv.Perm.decomposeFin.symm (0,σ)) := by decide +kernel
end ZhanLongest
