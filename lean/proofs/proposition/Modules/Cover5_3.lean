import CertCases

namespace ZhanLongest
theorem cover5_3 : ∀ σ : Equiv.Perm (Fin 4),
    covered5 (Equiv.Perm.decomposeFin.symm (3,σ)) := by decide +kernel
end ZhanLongest
