import Rule30.QuickStopTripwirePulseTable

/-! All possible eastern inputs are included at each time step.
Checking all phases also certifies absence of the pulse on a full return. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

def duration (d : Nat) := if d=2 then 11 else 22

def pulse (z : Nat) := z%2^32/2^28
def send (z : Nat) := z%2^28 + 10*2^28

def enters (a : Box) (i z : Nat) :=
  a.width=32 ∧ i<a.size ∧ a.get i=z

instance (a : Box) (i z : Nat) : Decidable (enters a i z) := by unfold enters;infer_instance

def port (d : Nat) (s : Slot) :=
  if d=1 ∧ s=.zero then frame 2 0 else
  if d=1 ∧ s=.eleven then frame 3 0 else start s

set_option maxRecDepth 15000
set_option maxHeartbeats 44000000
set_option Elab.async false

theorem route (d : Fin 5) : ∀t : Fin (duration d.val),
    let e := frame d.val (t.val+1)
    Pass (field t.val 1) (frame d.val t.val) e (edges d.val t.val) ∧ e.width≤32 := by
  obtain ⟨k,h⟩ := d
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with
    rfl|rfl|rfl|rfl|rfl <;> decide +revert +kernel

theorem startCheck (b : Bool) :
    enters (frame 0 0) b.toNat (Stop.entry 31 Window.normal b) := by
  cases b <;> decide +kernel

theorem closed : ∀i : Fin (frame 4 22).size,
    (frame 4 22).width=32 ∧ (frame 4 22).get i.val%2^31≠Window.normal := by
  decide +kernel

theorem access : ∀t : Fin 22, ∀i : Fin (frame 0 t.val).size,
    let z := (frame 0 t.val).get i.val
    let j := Lifetime.index (receive t.val) i.val
    (frame 0 t.val).width=32 ∧
      (enters (frame 4 t.val) j z ∨
        (pulse z≠10 ∧ enters (frame 1 t.val) j (send z))) := by
  decide +kernel

theorem intact : ∀t : Fin 23, ∀i : Fin (frame 1 t.val).size,
    let a := frame 1 t.val
    let z := a.get i.val
    fits a.width z ∧ 4≤a.width ∧ z.testBit 3=idle t.val ∧
    (t.val=11 → state (bits z)=.eleven) := by
  decide +kernel

theorem middle : ∀i : Fin (frame 3 11).size,
    let a := frame 3 11
    let z := a.get i.val
    fits a.width z ∧ state (bits z)=.eleven ∧ gate z=false := by
  decide +kernel

theorem bridge (d : Nat) (h : d=1 ∨ d=2 ∨ d=3) :
    ∀i : Fin (frame d (duration d)).size,
      let a := frame d (duration d)
      let z := a.get i.val
      let s := target (bits z)
      let e := port d s
      let j := Lifetime.index (exit d) i.val
      fits a.width z ∧ z%128=29 ∧ gate z=false ∧
      state (bits z)=(if d=2 then .zero else .one) ∧
      (d=3 → s=.zero ∨ s=.ten) ∧ e.width=a.width ∧ j<e.size ∧ e.get j=z := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

end Rule30.Quick.Stop.Free.Tripwire.Pulse
