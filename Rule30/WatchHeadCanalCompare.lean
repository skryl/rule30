import Rule30.WatchHeadCanalProtection

/-!
Two independent unary arguments are encoded by moving one defect
each along a common period-533 background. Only the first occupied
period needs a local calculation. Ignore the other defect whenever
it lies beyond that period.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

def slab : Nat := 0xf3f95bdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c

def base : Row := fun i => slab.testBit ((i-1)%533).toNat

def origin (k : Nat) : Int := 533*↑k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ i : Fin 533,
    slab.testBit (532-i.val)=ground 0 i.val := by decide +kernel

private theorem fold (i : Nat) : column (i%533)=column i := by
  by_cases e : i<533
  · rw [Nat.mod_eq_of_lt e]
  have h := fold (i-533)
  rw [show i%533=(i-533)%533 by omega,h,←periodic (i-533),show i-533+533=i by omega]
termination_by i

theorem intact (k : Nat) : Lower base (origin k) 0 := by
  intro i
  have h := table ⟨i%533,by omega⟩
  change slab.testBit (532-i%533) = ground 0 (i%533) at h
  rw [base,origin,show ((533*(k:Int)-↑i-1)%533).toNat=532-i%533 by omega,h]
  rw [ground,ground,field,field,fold]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
