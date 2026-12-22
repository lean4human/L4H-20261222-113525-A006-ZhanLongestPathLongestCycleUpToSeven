import ExchangeCertificates

namespace ZhanLongest

def order0123 : OrderCertificate 4 4 where
  blue := [0, 1, 2, 3]
  groups := ![0, 1, 2, 3, 0, 1, 2, 3]
  sides := fun i => decide (4 ≤ i.val)
  tours := [⟨[0, 1, 2, 3], [0, 1, 2, 3]⟩,
    ⟨[0, 1, 2, 3], [0, 1, 2, 7]⟩,
    ⟨[0, 1, 2, 3], [0, 1, 6, 3]⟩,
    ⟨[0, 1, 2, 3], [0, 1, 6, 7]⟩,
    ⟨[0, 1, 2, 3], [0, 5, 2, 3]⟩,
    ⟨[0, 1, 2, 3], [0, 5, 2, 7]⟩,
    ⟨[0, 1, 2, 3], [0, 5, 6, 3]⟩,
    ⟨[0, 1, 2, 3], [0, 5, 6, 7]⟩,
    ⟨[0, 1, 2, 3], [4, 1, 2, 3]⟩,
    ⟨[0, 1, 2, 3], [4, 1, 2, 7]⟩,
    ⟨[0, 1, 2, 3], [4, 1, 6, 3]⟩,
    ⟨[0, 1, 2, 3], [4, 1, 6, 7]⟩,
    ⟨[0, 1, 2, 3], [4, 5, 2, 3]⟩,
    ⟨[0, 1, 2, 3], [4, 5, 2, 7]⟩,
    ⟨[0, 1, 2, 3], [4, 5, 6, 3]⟩,
    ⟨[0, 1, 2, 3], [4, 5, 6, 7]⟩]
  paths := []
  split := none

theorem order0123_tours : order0123.ToursValid := by decide +kernel

theorem order0123_ordinary : order0123.OrdinaryValid := by decide +kernel

theorem order0123_split : order0123.SplitValid := by decide +kernel

end ZhanLongest
