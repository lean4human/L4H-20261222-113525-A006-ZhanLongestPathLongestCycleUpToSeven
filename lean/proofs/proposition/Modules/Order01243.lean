import ExchangeCertificates

namespace ZhanLongest

def order01243 : OrderCertificate 5 4 where
  blue := [0, 1, 2, 4, 3]
  groups := ![0, 1, 3, 2, 3, 0, 1, 3, 2, 3]
  sides := fun i => decide (5 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4], [0, 1, 2, 3, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [0, 1, 7, 3, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [0, 1, 2, 8, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [0, 1, 7, 8, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [0, 6, 2, 3, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [0, 6, 7, 3, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [0, 6, 2, 8, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [0, 6, 7, 8, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [5, 1, 2, 3, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [5, 1, 7, 3, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [5, 1, 2, 8, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [5, 1, 7, 8, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [5, 6, 2, 3, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [5, 6, 7, 3, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [5, 6, 2, 8, 4]⟩,
    ⟨[0, 1, 2, 4, 3], [5, 6, 7, 8, 9]⟩]
  paths := []
  split := none

theorem order01243_tours : order01243.ToursValid := by decide +kernel

theorem order01243_ordinary : order01243.OrdinaryValid := by decide +kernel

theorem order01243_split : order01243.SplitValid := by decide +kernel

end ZhanLongest
