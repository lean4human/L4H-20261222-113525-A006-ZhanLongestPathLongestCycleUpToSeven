import ExchangeCertificates

namespace ZhanLongest

def order0132 : OrderCertificate 4 3 where
  blue := [0, 1, 3, 2]
  groups := ![0, 2, 1, 2, 0, 2, 1, 2]
  sides := fun i => decide (4 ≤ i.val)
  tours := [⟨[0, 1, 2, 3], [0, 1, 2, 3]⟩,
    ⟨[0, 1, 3, 2], [0, 5, 2, 7]⟩,
    ⟨[0, 1, 2, 3], [0, 1, 6, 3]⟩,
    ⟨[0, 1, 3, 2], [0, 5, 6, 7]⟩,
    ⟨[0, 1, 2, 3], [4, 1, 2, 3]⟩,
    ⟨[0, 1, 3, 2], [4, 5, 2, 7]⟩,
    ⟨[0, 1, 2, 3], [4, 1, 6, 3]⟩,
    ⟨[0, 1, 3, 2], [4, 5, 6, 7]⟩]
  paths := []
  split := none

theorem order0132_tours : order0132.ToursValid := by decide +kernel

theorem order0132_ordinary : order0132.OrdinaryValid := by decide +kernel

theorem order0132_split : order0132.SplitValid := by decide +kernel

end ZhanLongest
