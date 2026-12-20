import Rule30.GridRevisitMajorityLookupTrial
import Rule30.BobbinRelayRecPhysical

/-!
A causal test on the exact same finite row as the lookup. Assign one generated value, then evolve Rule 30 normally through the remaining operations.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Edge

theorem trialRay (v : List Op) (u : Input) (t n d i : Nat) (z : Bool)
    (l : 2*d≤i) (r : i≤Script.port v.length) :
    let c := (↑(Script.center v.length):Int)+↑t
    Rule30.run (Rec.trial (Script.row v u) t (c-↑n) z) d (c+↑d-↑i)=
      steps (RingScan.replace (steps (Script.raw v u) (8+t)) n z) d i := by
  dsimp only
  induction d generalizing i with
  | zero =>
    simp only [run,Rec.trial,steps,RingScan.replace,Int.natCast_zero,Int.add_zero]
    rw [Script.ray v u _ r]
    simp
    split <;> split <;> first | rfl | omega
  | succ d ih =>
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm 2 k] at g
    subst i
    let c : Int := ↑(Script.center v.length)+↑t
    change Rule30.run _ _ (c+↑(d+1:Nat)-↑(k+2:Nat))=_
    rw [Rule30.run,Rule30.step,steps,push,
      show c+↑(d+1:Nat)-↑(k+2:Nat)-1=c+↑d-↑(k+2:Nat) by omega,
      show c+↑(d+1:Nat)-↑(k+2:Nat)+1=c+↑d-↑k by omega,
      show c+↑(d+1:Nat)-↑(k+2:Nat)=c+↑d-↑(k+1:Nat) by omega]
    unfold c
    rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
    rfl

theorem placed (p : List Op) (m : Nat) (u d e : Input) (w : j<m) (z : Bool)
    (t k : Nat) (r : 2*t≤cut p j+k) (l : k≤492) :
    let y := Rec.trial (row p m u d e) (tick p j) (site m j) z
    Rule30.run y t (site m j+↑t-↑k)=
      steps (press (steps (raw p m u d e) (drift p j)) (cut p j) z) t (cut p j+k) := by
  have s := (sizes p m).1
  have c : site m j=↑(Script.center (start p m).length)+↑(tick p j)-↑(cut p j) := by
    unfold site Script.center tick Script.date cut Script.port
    omega
  have a : 8+tick p j=drift p j+5 := by unfold tick Script.date drift;omega
  have q : cut p j+k≤Script.port (start p m).length := by unfold cut Script.port;omega
  rw [c,show ↑(Script.center (start p m).length)+↑(tick p j)-↑(cut p j)+↑t-↑k=
      (↑(Script.center (start p m).length):Int)+↑(tick p j)+↑t-↑(cut p j+k:Nat) by omega]
  dsimp only
  rw [row,trialRay _ _ _ _ _ _ _ r q,a,steps_add]
  rfl

end Edge

theorem control (l : Safe p u 0) (d e : Input) (w : address p u<m) (z : Bool) :
    let i:=address p u
    let f:=site m i
    let y:=Rec.trial (row p m u d e) (tick p i) f z
    Rule30.run y 168 (f-78)=(z || e i) ∧ Rule30.run y 172 (f-74)=true ∧
    Rule30.run y 336 (f-156)=true ∧ Rule30.run y 340 (f-152)=(!(z || e i)) := by
  obtain ⟨h,s,t⟩ := Edge.reach l d e w
  have r := Edge.trial (by unfold Edge.cut Script.port;omega) h t z
  have q (t k : Nat) (a : 2*t≤318+k) (b : k≤492) :=
    Edge.placed p m u d e w z t k (by unfold Edge.cut Script.port;omega) b
  dsimp only
  generalize T : site m (address p u)=f at *
  have a := q 168 246 (by decide) (by decide)
  have b := q 172 246 (by decide) (by decide)
  have c := q 336 492 (by decide) (by decide)
  have e' := q 340 492 (by decide) (by decide)
  dsimp only at a b c e'
  rw [show f-78=f+↑(168:Nat)-↑(246:Nat) by omega,a,
      show f-74=f+↑(172:Nat)-↑(246:Nat) by omega,b,
      show f-156=f+↑(336:Nat)-↑(492:Nat) by omega,c,
      show f-152=f+↑(340:Nat)-↑(492:Nat) by omega,e']
  exact r

end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
