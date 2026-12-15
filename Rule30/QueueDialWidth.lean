import Rule30.QueueDialArrival

/-!
Both eastern context lengths are sharp for this contact and arbitrary
continuations. Dropping the last required bit can reverse the outcome
at every western station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial
open Tower.Sentry.Canal
open Packet

private theorem context {z w : Nat} {v : Bool}
    (l : ∀ i : Fin 40,z.testBit i.val=Tower.Sentry.Canal.ground 5 (40-i.val))
    (m : z.testBit 40=v)
    (r : ∀ i : Fin w,z.testBit (41+i.val)=(24:Nat).testBit i.val) :
    let x := lay (-41) 6 z
    Relay.West x 0 ∧ x 0=v ∧ Has x 1 w 24 := by
  refine ⟨fun i hi => ?_,?_,fun i hi => ?_⟩
  · by_cases h : i≤40
    · rw [show (0:Int)-↑i= -41+1+↑(40-i:Nat) by omega,Tower.Sentry.Canal.upper]
      have q := l ⟨40-i,by omega⟩
      dsimp only at q
      rw [show 40-(40-i)=i by omega] at q
      exact q
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+41 := ⟨i-41,by omega⟩
    rw [show (0:Int)-↑(j+41:Nat)= -41-↑j by omega,lower,
      Tower.Sentry.Canal.ground,Tower.Sentry.Canal.ground,skew]
  · exact (Tower.Sentry.Canal.upper (-41) 6 z 40).trans m
  rw [show (1:Int)+↑i= -41+1+↑(41+i:Nat) by omega,Tower.Sentry.Canal.upper]
  exact (r ⟨i,hi⟩).symm

/-- A true bit and the first 17 correct context cells can stay quiet forever. -/
theorem shortHigh :
    ∃ x : Row,Relay.West x 0 ∧ x 0=true ∧ Has x 1 17 24 ∧ Off x (-41) := by
  let z := 0x40031de7ede719c
  have c := context (z:=z) (w:=17) (v:=true) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨_,c.1,c.2.1,c.2.2,Tower.Sentry.Canal.silent (k:=228) (by decide +kernel) _⟩

/-- A false bit and the first 10 correct context cells can launch a packet. -/
theorem shortLow :
    ∃ x : Row,Relay.West x 0 ∧ x 0=false ∧ Has x 1 10 24 ∧
      ∀ n : Nat, First x (-41-41*↑n) (161+129*n) ∧
        Tower.Sentry.Canal.Pulse (run x (161+129*n)) (-41-41*↑n) := by
  let z := 0x24830de7ede719c
  have c := context (z:=z) (w:=10) (v:=false) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h := Tower.Sentry.Canal.signal (t:=6) (z:=z) (k:=161) (by decide +kernel) (-41)
  exact ⟨_,c.1,c.2.1,c.2.2,deliver h.1 h.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial
