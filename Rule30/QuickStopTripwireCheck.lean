import Rule30.QuickStopTripwireTable

/-! All propagation and transfers are checked under kernel reduction. -/
namespace Rule30.Quick.Stop.Free.Tripwire

def start (s : Slot) := stage s.number 0
def finish (s : Slot) := stage s.number 11

set_option maxRecDepth 9000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem route (s : Slot) : ∀t : Fin 11,
    Pass (field t.val 1) (stage s.number t.val)
      (stage s.number (t.val+1)) (link s.number t.val) ∧
    (stage s.number (t.val+1)).width≤35 := by
  cases s <;> decide +kernel

theorem source (s : Slot) : ∀i : Fin (start s).size,
    let w := (start s).width
    let z := (start s).get i.val
    fits w z ∧ gate z=false ∧ target (bits z)=s := by
  cases s <;> decide +kernel

theorem arrival (s : Slot) : ∀i : Fin (finish s).size,
    let w := (finish s).width
    let z := (finish s).get i.val
    let b := start (target (bits z))
    let j := Lifetime.index (transfer s.number) i.val
    12≤w ∧ if s=.alarm then gate z=true else
      fits w z ∧ state (bits z)=s ∧ w=b.width ∧ j<b.size ∧ b.get j=z := by
  cases s <;> decide +kernel

theorem input :
    (start .eleven).width=32 ∧ initial<(start .eleven).size ∧
    (start .eleven).get initial=2*0x2432328e+1 ∧
    state (bits ((start .eleven).get initial))=.one := by
  decide +kernel

end Rule30.Quick.Stop.Free.Tripwire
