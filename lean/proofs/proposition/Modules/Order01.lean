import ExchangeCertificates

namespace ZhanLongest

def order01 : OrderCertificate 2 2 where
  blue := [0, 1]
  groups := ![0, 1, 0, 1]
  sides := fun i => decide (2 ≤ i.val)
  tours := [⟨[0, 1], [0, 1]⟩,
    ⟨[0, 1], [0, 3]⟩,
    ⟨[0, 1], [1, 2]⟩,
    ⟨[0, 1], [2, 3]⟩]
  paths := []
  split := none

theorem order01_tours : order01.ToursValid := by decide +kernel

theorem order01_ordinary : order01.OrdinaryValid := by decide +kernel

theorem order01_split : order01.SplitValid := by decide +kernel

end ZhanLongest
