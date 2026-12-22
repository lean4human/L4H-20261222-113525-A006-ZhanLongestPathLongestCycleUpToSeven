import ExchangeCertificates

namespace ZhanLongest

def order014352 : OrderCertificate 6 3 where
  blue := [0, 1, 4, 3, 5, 2]
  groups := ![0, 2, 2, 1, 2, 2, 0, 2, 1, 2, 2, 2]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 4, 3, 5, 2], [0, 7, 3, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 8, 4, 5]⟩,
    ⟨[0, 1, 4, 3, 5, 2], [0, 7, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 4, 3, 5, 2], [6, 7, 3, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 8, 4, 5]⟩,
    ⟨[0, 1, 4, 3, 5, 2], [6, 7, 8, 9, 10, 11]⟩]
  paths := [⟨[0, 1, 2, 5, 3, 4], [1, 0, 2, 3, 4, 5]⟩, ⟨[0, 1, 2, 5, 3, 4], [2, 3, 4, 1, 0, 5]⟩, ⟨[1, 0, 2, 3, 4, 5], [2, 5, 0, 1, 4, 3]⟩, ⟨[2, 1, 0, 5, 3, 4], [1, 0, 2, 5, 4, 3]⟩]
  split := none

theorem order014352_tours : order014352.ToursValid := by decide +kernel

theorem order014352_ordinary : order014352.OrdinaryValid := by decide +kernel

theorem order014352_split : order014352.SplitValid := by decide +kernel

end ZhanLongest
