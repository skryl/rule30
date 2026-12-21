import Rule30.TrackSpoolSpindlePortalAction
import Rule30.GridRevisitClockRailCounterRestartInput

/-!
The source is an ordinary Restart script. One literal at tape index 2
selects its starting marker. The register, its initial phase and the
script are identical on the two preparations. The count used to
set the terminal date comes from running the script.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

def plate (r : Nat) :=
  Rec.concat (seed false).testBit 32 (fun k=>initial r (-↑(k+1:Nat)))
def name (v : List Op) (a : Bool) (r : Nat) : Tape :=
  Rec.concat (fun i=>decide (i=2) && a) 3 (Renew.adapter .keep (Restart.load v (plate r)))
def cut (v : List Op) := 22+Restart.span v
def installed (v : List Op) (a : Bool) (r : Nat) := steps (name v a r) (Restart.delay v)
def count (v : List Op) (a : Bool) := (Restart.finish v (0,a)).1
def marker (v : List Op) (a : Bool) := (Restart.finish v (0,a)).2

variable {x : Tape} {n i r : Nat} {a b : Bool} {v : List Op}

theorem input (v : List Op) (a b : Bool) (r : Nat) :
    name v a r 2=a ∧ ∀i,i≠2 → name v a r i=name v b r i := by
  refine ⟨by simp [name,Rec.concat],?_⟩
  intro i e
  simp [name,Rec.concat,e]

theorem ready (l : 2≤n) (p : Primed x n pulse (15*i) (Turn.lead b))
    (e : drop x n=plate r) : Loaded x n i b r := by
  obtain ⟨u,d⟩ := Stage.unpack e
  refine ⟨⟨l,u,p⟩,?_⟩
  intro z a
  let k := (-z-1).toNat
  have h : z= -↑(k+1:Nat) := by unfold k;omega
  rw [h,pin,show n+31+(k+1)=n+32+k by omega]
  exact congrFun d k

theorem active (h : Restart.Valid v (0,a)) (r : Nat) :
    Loaded (installed v a r) (cut v) (Board.count v a) (Board.marker v a) r := by
  have t : drop (name v a r) (2+1)=Renew.adapter .keep (Restart.load v (plate r)) := Rec.tail ..
  obtain ⟨g,d⟩ := Renew.release (by decide) t
  rw [(input v a a r).1] at g
  obtain ⟨l,p,e⟩ := Restart.execute ⟨by decide,g,d⟩ h
  rw [installed,Restart.delay,steps_add]
  exact ready l p e

theorem rowShift (x : Tape) (t : Nat) :
    RingScan.row (steps x t)=Ruler.frame (RingScan.row x) t := by
  funext j
  rw [RingScan.row]
  split
  · rename_i a
    have u : ∀i≥1, RingScan.row x i=(fun _ : Int=>false) i := by
      intro i l;rw [RingScan.row,if_pos (by omega)]
    rw [Ruler.same u t j (by omega)]
    suffices e : Ruler.frame (fun _=>false) t=fun _=>false from by rw [e]
    clear a j
    induction t with
    | zero => exact Ruler.origin _
    | succ t ih => funext k;rw [HeadPilot.tick,ih];rfl
  rw [←run_eq,atTime,Cascade.frame,Ruler.frame]
  congr 1;omega

theorem real (v : List Op) (a : Bool) (r t : Nat) (z : Int) :
    live (installed v a r) (cut v) t z=
    Rule30.run (RingScan.row (name v a r)) (Restart.delay v+t)
      (↑(Restart.delay v+t:Nat)-↑(cut v+31:Nat)+z) := by
  rw [installed,live,rowShift,←Ruler.add,Ruler.frame]
  congr 1;omega

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
