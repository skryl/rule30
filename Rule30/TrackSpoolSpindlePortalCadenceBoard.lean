import Rule30.TrackSpoolSpindlePortalCadenceTrain

/-!
Install the 45-site device directly in the continuation of a
Restart script. Its operands have no dependence on the input pin
or on the time or state reached by the script. A finite prefix
suffices for every certified use, including the longer branch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

def plate (s : State) := Rec.concat (word s).testBit 45 (fun _=>false)
def program (v : List Op) (a : Bool) (s : State) : Tape :=
  Rec.concat (fun i=>decide (i=2) && a) 3 (Renew.adapter .keep (Restart.load v (plate s)))
def finite (v : List Op) (a : Bool) (s : State) : Row :=
  RingScan.row (fun i=>if i<Board.cut v+45 then program v a s i else false)
def front (v : List Op) (a : Bool) (s : State) :=
  Ruler.frame (finite v a s) (Restart.delay v)
def port (v : List Op) : Int := -↑(Board.cut v)

variable {v : List Op} {a : Bool} {k : Nat}

theorem input (v : List Op) (a b : Bool) (s : State) :
    finite v a s (-2)=a ∧ ∀i,i≠ -2 → finite v a s i=finite v b s i := by
  constructor
  · have z : (2:Nat)<Board.cut v+45 := by omega
    change (if 2<Board.cut v+45 then program v a s 2 else false)=a
    simp [z,program,Rec.concat]
  intro i u
  have t : (-i).toNat≠2 := by omega
  simp [finite,RingScan.row,program,Rec.concat,t]

theorem blank (v : List Op) (a : Bool) (s : State) (i : Int)
    (e : i<port v-44 ∨ 0<i) : finite v a s i=false := by
  unfold finite RingScan.row
  split
  · rfl
  dsimp only
  rw [if_neg (by unfold port at e;omega)]

theorem prepared (h : Restart.Valid v (0,a)) (s : State) :
    Holds (front v a s) (port v) s ∧ Beats (front v a s) (port v) (Board.count v a) := by
  have u : drop (program v a s) (2+1)=Renew.adapter .keep (Restart.load v (plate s)) :=
    Rec.tail ..
  obtain ⟨g,d⟩ := Renew.release (by decide) u
  rw [show program v a s 2=a by simp [program,Rec.concat]] at g
  obtain ⟨l,p,e⟩ := Restart.execute ⟨by decide,g,d⟩ h
  obtain ⟨r,m⟩ := launch l p (s:=s) (Stage.unpack e).1
  rw [←steps_add,Board.rowShift] at r m
  have physical : ∀z,port v-44≤z →
      finite v a s z=RingScan.row (program v a s) z := by
    unfold port
    intro z c
    unfold finite RingScan.row
    split
    · rfl
    dsimp only
    rw [if_pos (by omega)]
  have t := Ruler.same physical (Restart.delay v)
  refine ⟨?_,?_⟩
  · intro i hi
    exact (t _ (by omega)).trans (r i hi)
  intro k u
  exact (m k u).same (fun z a=> Ruler.same t (15*k) z (by change port v<z at a;omega))

theorem report (h : Restart.Valid v (0,a)) (s : State) (l : k<Board.count v a) :
    let x := finite v a s
    let t := Restart.delay v+15*k
    let j := port v-43
    let out := result (states s k)
    Rule30.run x (t+3) (j+↑(t+3:Nat))=out ∧
    Rule30.run x (t+15) (j+↑(t+15:Nat))=out := by
  obtain ⟨b,c⟩ := prepared h s
  have p := b.later c (Nat.le_of_lt l)
  have z := p.value (c k l)
  have u := (p.advance (c k l)).read.2.2.2.1
  unfold front at z u
  rw [←Ruler.add,←Ruler.add] at z u
  exact ⟨z,u⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
