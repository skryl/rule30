import Rule30.BobbinRelayRailTwinQuartetTransducerRun
import Rule30.BobbinRelayRailTwinQuartetLineWall

/-!
A finite prefix of independent two-bit inputs followed by one fixed
periodic controller. The machine's generated state and score become
the new controller's initial conditions. No orbit boundary is reset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 4600

namespace Port

def header (a b : Bool) :=
  Rec.concat (fun j=>if j=2 then a else false) 3
    (Rec.concat Stage.Renew.Op.keep.word.testBit 19
      (Closure.prepare 4 (Closure.loader b (fun _=>false))))

theorem assembled (a b : Bool) (s : Tape) :
    seed a b s=Rec.concat (header a b) 1223 (Closure.prepare 891 s) := by
  change Rec.concat (fun j=>if j=2 then a else false) 3
    (Rec.concat Stage.Renew.Op.keep.word.testBit 19 (Closure.prepare 4 (Closure.loader b s)))=_
  rw [(Closure.Form.loader b).replace 4 s (fun _=>false),Closure.assoc,Closure.assoc]
  rw [header,Closure.assoc]

end Port

namespace Transducer

def high (seed : State) := decide (seed=2)
def low (seed : State) := decide (seed=1)
def wall (g : State → Output) := Line.Wall.stock false false (word (fun _ _=>g))
def tail (g : State → Output) : Script := fun _ _ _=>g
def zero : Tape := fun _=>false

def board (seed : State) (f : Script) (u v : Tape) (j : Nat) (s : Tape) :=
  Port.seed (high seed) (low seed) (body f u v j s)

variable (seed : State) (f : Script) (u v : Tape) (j : Nat) (s : Tape) (g : State → Output)

theorem init :
    AtLabel (steps (board seed f u v j s) 891) 1223 0 (label seed) ∧
    drop (steps (board seed f u v j s) 891) 1223=body f u v j s := by
  have z := Port.launch (high seed) (low seed) (body f u v j s)
  rw [(by decide : ∀i,input (high i) (low i)=label i) seed] at z
  exact z

theorem arrive :
    AtLabel (steps (board seed f u v j s) (891+479460*j)) (1223+640785*j)
      (count f u v seed j) (label (state f u v seed j)) ∧
    drop (steps (board seed f u v j s) (891+479460*j)) (1223+640785*j)=s := by
  obtain ⟨h,d⟩ := init seed f u v j s
  have e := run h d
  rw [Nat.zero_add,←steps_add] at e
  exact e

theorem layout :
    board seed f u v j s=Rec.concat (Port.header (high seed) (low seed)) 1223
      (Rec.concat (Closure.prepare 891 (body f u v j zero)) (640785*j) (Closure.prepare (891+479460*j) s)) := by
  rw [board,Port.assembled,(shape f u v j).replace 891 s zero]

theorem inputs (k i : Nat) (l : k<j) (h : i<640785) :
    board seed f u v j s (1223+(640785*k+i))=(Line.pinout (word (f k)) i).read (u k) (v k) := by
  rw [layout,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left,Rec.concat,if_pos (by omega)]
  exact projection (by decide) l h _ _ _ _

theorem wide : Line.width (word (fun _ _=>g))=640785 := (size _).width
theorem time : Line.time (word (fun _ _=>g))=479460 := (size _).time

theorem exterior (k : Nat) :
    board seed f u v j (wall g) (1223+640785*j+k)=
      (Line.pinout (word (fun _ _=>g)) (k%640785)).read false false := by
  rw [layout,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    show 1223+640785*j+k-1223-640785*j=k by omega,wall,
    Line.Wall.literal (by rw [wide];decide) (by rw [time]) (size _).phase _ _ (by omega),wide]

theorem running (k : Nat) :
    let start := state f u v seed j
    let t := 891+479460*j+479460*k
    let n := 1223+640785*j+640785*k
    AtLabel (steps (board seed f u v j (wall g)) t) n
      (count f u v seed j+count (tail g) zero zero start k)
      (label (state (tail g) zero zero start k)) ∧
    drop (steps (board seed f u v j (wall g)) t) n=wall g := by
  obtain ⟨h,d⟩ := arrive seed f u v j (wall g)
  have e : body (tail g) zero zero k (wall g)=wall g :=
    Line.Wall.finite (p:=word (fun _ _=>g)) (by rw [wide];decide) _ _ _ _
  have q := run h (d.trans e.symm)
  rw [←steps_add] at q
  exact q

end Transducer
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
