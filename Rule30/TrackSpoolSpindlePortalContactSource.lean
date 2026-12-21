import Rule30.TrackSpoolSpindlePortalContactDrive

/-!
A Restart program with one input literal issues the native pulse
clock. At the last launch the marker replacing the clock is cold.
Only the 11 receiver and a blank register are requested at release.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {x : Tape} {n k : Nat} {a b : Bool} {v : List Op}

def place (x : Tape) (n : Nat) : Row := fun z=>RingScan.row x (z+1-↑n)

theorem placed (x : Tape) (n t : Nat) :
    Ruler.frame (place x n) t=place (steps x t) n := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    funext z
    rw [HeadPilot.tick,ih]
    unfold place
    rw [show RingScan.row (steps x (t+1))=Ruler.frame (RingScan.row (steps x t)) 1 by
      rw [steps_add,Board.rowShift],HeadPilot.tick,Ruler.origin,
      show z+1+1-↑n=z+1-↑n+1 by omega,show z+2+1-↑n=z+1-↑n+2 by omega]

theorem source (h : Primed x n pulse (15*k) (Turn.lead b)) (l : 2≤n) :
    Driven (place x n) k := by
  constructor
  · intro i u t w
    have e := Cadence.supply l h i u t w
    rw [←Ruler.add,←Board.rowShift] at e
    rw [←Ruler.add,placed,place,place,
      show (-1:Int)+1+1-↑n= -↑n+1 by omega,show (-1:Int)+2+1-↑n= -↑n+2 by omega]
    exact e
  have f : trit (steps x (15*k)) n 0=cold :=
    sent h.mark (by cases b <;> decide)
  have g := (Cadence.edges (steps x (15*k)) l 0).2
  rw [Ruler.origin,f] at g
  rw [placed,place,place,show (0:Int)+1-↑n= -↑n+1 by omega,
    show (1:Int)+1-↑n= -↑n+2 by omega]
  exact g

def receiver : Tape := fun r=>decide (r<2)
def supplyTape (v : List Op) (a : Bool) : Tape :=
  Rec.concat (fun i=>decide (i=2) && a) 3 (Renew.adapter .keep (Restart.load v receiver))
def raw (v : List Op) (a : Bool) := place (supplyTape v a) (Board.cut v)
def initial (v : List Op) (a : Bool) := Ruler.frame (raw v a) (Restart.delay v)

theorem supplies (h : Restart.Valid v (0,a)) :
    Driven (initial v a) (Board.count v a) ∧ (∀j,Aligned (initial v a) seed j) := by
  have e : drop (supplyTape v a) (2+1)=Renew.adapter .keep (Restart.load v receiver) :=
    Rec.tail ..
  obtain ⟨g,d⟩ := Renew.release (by decide) e
  rw [show supplyTape v a 2=a by simp [supplyTape,Rec.concat]] at g
  obtain ⟨l,p,s⟩ := Restart.execute ⟨by decide,g,d⟩ h
  rw [initial,raw,placed,Restart.delay,steps_add]
  refine ⟨source p l,?_⟩
  intro j z _ u
  have q := congrFun s (-z-1).toNat
  rw [place,show z+1-↑(Board.cut v)= -↑(22+Restart.span v+(-z-1).toNat:Nat) by
    unfold Board.cut;omega,Cadence.tape]
  change drop _ _ _=_
  rw [q,seed,if_neg (by omega),receiver,Bool.eq_iff_iff,
    decide_eq_true_iff,decide_eq_true_iff]
  omega

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
