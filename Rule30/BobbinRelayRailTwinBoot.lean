import Rule30.BobbinRelayRailTwin

/-! A short direct launch with one inverse pulse and a cold forward boundary. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

def start (s : Tape) := Rec.concat (Nat.testBit 0x3f1ad1) 26 s

theorem boot (s : Tape) : At (start s) 26 (Short.line 1) ∧
    state (steps (start s) 1) 26=cold ∧ drop (start s) 26=s := by
  have e : ∀ i<26,start s i=Nat.testBit 0x3f1ad1 i := fun i l => if_pos l
  have f : ∀ i<26,steps (start s) 1 i=push (Nat.testBit 0x3f1ad1) i := by
    intro i l
    change push (start s) i=_
    match i with
    | 0 => exact e _ l
    | 1 => rw [push,push,e _ l,e _ (by decide)]
    | j+2 => rw [push,push,e _ l,e _ (by omega),e _ (by omega)]
  refine ⟨(launch e _).trans ?_,?_,?_⟩
  · decide +kernel
  · exact (List.cons.inj (show trace (steps (start s) 1) 26 1=[cold] from
      (launch f _).trans (by decide +kernel))).1
  · funext i
    rw [drop,start,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
