import Rule30.BobbinLogicReturnCyclerRelayRead

/-! The shared clock and the output table are independent of the
stored instruction and the initial register. The result is a single
bit in the ordinary binary source after 6k+10 sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
open Action (act)
open Calls.Cut
open Sensor (residue tag complete balance probe)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

abbrev Answer := Bool → Digit → Bool

def desired (f : Answer) (a q : Digit) :=
  residue (f (which a q) (a-4)) - tag a q - tailPhase a q
def setup (f : Answer) (a : Digit) := balance (desired f a)
def stage (f : Answer) := Sensor.program (setup f) ++ probe

theorem chosen (b : Bool) (n : Nat) (f : Answer) :
    ∃w k q,(turns ⟨4,fields b n ++ stage f⟩ 3).ones =
      w ++ [residue (f b (phase n)) + Sensor.boost k q] := by
  obtain ⟨a,q,c,d,g⟩ := decode b n
  have h : act (fields b n ++ Sensor.program (setup f)) (trace a q)=
      [a,q,tailPhase a q + complete (setup f a) q] := by
    rw [Action.append,g,Sensor.load]
  let z := tailPhase a q + complete (setup f a) q
  have t : 4::act probe [a,q,z]=trace a q ++ [(send z (Sensor.penultimate a q)).write] :=
    congrArg (List.cons 4) (List.cons.inj (Sensor.headProbe a q z)).2
  have r := Scale.joined h t
  rw [Sensor.tailProbe] at r
  have f0 : z+tag a q=residue (f b (phase n)) +
      Sensor.boost (2*Sensor.sum (desired f a)) q := by
    rw [show z=tailPhase a q + complete (setup f a) q from rfl,
      setup,Sensor.filled,balance,desired,c,d]
    exact (show ∀x y d z : Digit,x+(d-y-x+z)+y=d+z by decide) _ _ _ _
  have j := congrArg State.ones r
  change (turns ⟨4,fields b n ++ Sensor.program (setup f) ++ probe⟩ 3).ones =
      _ ++ (_ ++ [z+tag a q]) at j
  rw [List.append_assoc,←List.append_assoc _ _ [z+tag a q],f0] at j
  exact ⟨_,_,_,j⟩

def input (b : Bool) (k n : Nat) (f : Answer) :=
  Energy.literal 0 (data b n++install k (stage f))

theorem bit (b : Bool) (k n : Nat) (f : Answer) :
    let w := input b k n f
    (line source w (stamp w (6*k+10))).reverse[2]? =
      some (f b (phase (count b k n))) := by
  dsimp only
  obtain ⟨v,i,j,g⟩ := chosen b (count b k n) f
  rw [show 6*k+10=(6*k+6+3)+1 from rfl,stamp,produced,Fifo.exact,input,
    Energy.install,turns.add _ (6*k+6) 3,expose,g,children,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,
    List.getElem?_append_left]
  · exact Sensor.third _ _ _
  · exact (show ∀v k q,2 < (Sensor.signal v k q).reverse.length by decide) _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
