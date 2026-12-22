import CertCases

namespace ZhanLongest
theorem cover5_4 : ∀ σ : Equiv.Perm (Fin 4),
    covered5 (Equiv.Perm.decomposeFin.symm (4,σ)) := by decide +kernel
end ZhanLongest
