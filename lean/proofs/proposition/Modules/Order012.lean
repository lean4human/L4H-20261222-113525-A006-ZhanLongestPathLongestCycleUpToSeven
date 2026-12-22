import ExchangeCertificates

namespace ZhanLongest

def order012 : OrderCertificate 3 3 where
  blue := [0, 1, 2]
  groups := ![0, 1, 2, 0, 1, 2]
  sides := fun i => decide (3 ≤ i.val)
  tours := [⟨[0, 1, 2], [0, 1, 2]⟩,
    ⟨[0, 1, 2], [0, 1, 5]⟩,
    ⟨[0, 1, 2], [0, 4, 2]⟩,
    ⟨[0, 1, 2], [0, 4, 5]⟩,
    ⟨[0, 1, 2], [3, 1, 2]⟩,
    ⟨[0, 1, 2], [3, 1, 5]⟩,
    ⟨[0, 1, 2], [3, 4, 2]⟩,
    ⟨[0, 1, 2], [3, 4, 5]⟩]
  paths := []
  split := none

theorem order012_tours : order012.ToursValid := by decide +kernel

theorem order012_ordinary : order012.OrdinaryValid := by decide +kernel

theorem order012_split : order012.SplitValid := by decide +kernel

end ZhanLongest
