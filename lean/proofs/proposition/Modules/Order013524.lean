import ExchangeCertificates

namespace ZhanLongest

def order013524 : OrderCertificate 6 2 where
  blue := [0, 1, 3, 5, 2, 4]
  groups := ![0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 3, 5, 2, 4], [0, 7, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 3, 5, 2, 4], [6, 7, 8, 9, 10, 11]⟩]
  paths := [⟨[0, 1, 2, 4, 5, 3], [1, 0, 4, 3, 2, 5]⟩, ⟨[0, 1, 2, 5, 3, 4], [2, 3, 1, 0, 4, 5]⟩, ⟨[0, 1, 3, 4, 5, 2], [3, 5, 0, 1, 2, 4]⟩, ⟨[1, 0, 4, 3, 2, 5], [2, 4, 5, 0, 1, 3]⟩, ⟨[1, 0, 5, 2, 3, 4], [0, 1, 3, 5, 4, 2]⟩, ⟨[1, 0, 5, 3, 2, 4], [3, 4, 0, 1, 2, 5]⟩, ⟨[2, 1, 0, 4, 5, 3], [4, 2, 3, 1, 0, 5]⟩]
  split := none

theorem order013524_tours : order013524.ToursValid := by decide +kernel

theorem order013524_ordinary : order013524.OrdinaryValid := by decide +kernel

theorem order013524_split : order013524.SplitValid := by decide +kernel

end ZhanLongest
