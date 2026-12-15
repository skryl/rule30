import Rule30.TwoFiveGuardedPeriodic
import Rule30.RecurrentWrite

/-! Equal time and width give returns to the very same physical
site. A guarded bit may be changed at any return. All subsequent
observations continue to hold. -/
namespace Rule30.Two.Feedback.Five.Guarded
open Routing.Op (LeftEq)
open Recurrent (toggle)

def Ready (d : Tile) (x : Row) :=
  LeftEq x (tape (fun _ => d) 0) ∧ x 1=true

variable {x : Row} {d : Tile} {t : Nat}

theorem start (d : Tile) (q : Bool) : Ready d (constant d q) :=
  ⟨fun _ hi => if_pos hi,by simp [constant,seed]⟩

theorem Ready.edit (h : Ready d x) : Ready d (toggle x 0) := by
  refine ⟨?_,(if_neg (by decide : (1:Int)≠0)).trans h.2⟩
  intro i hi
  rw [toggle,if_neg (by omega),h.1 _ hi]

theorem still (x : Row) (d : Tile) (ht : d.ticks=t) (hw : d.cells=t) :
    d.exit x=run x t := by
  funext i
  rw [Tile.exit,after,ht,hw,Rotor.Front.shift,Ruler.frame,show i+ -↑t+↑t=i by omega]

theorem Ready.advance (a : Ready d x) (ht : d.ticks=t) (hw : d.cells=t) :
    d.Observed x ∧ Ready d (run x t) ∧ run x t 0=d.act (x 0) := by
  let p : Stream := fun _ => d
  have b := supply p 0
  rw [repeated (p:=p) (i:=0) (k:=1) (fun _ _ => rfl)] at b
  have u := d.send (y:=tape p 0) (a.1.trans b) a.2
  change d.Observed x ∧ LeftEq (d.exit x) _ ∧ d.exit x 0=_ ∧ d.exit x 1=true at u
  rw [still x d ht hw] at u
  exact ⟨u.1,⟨u.2.1,u.2.2.2⟩,u.2.2.1⟩

theorem Ready.live (a : Ready d x) (ht : d.ticks=t) (hw : d.cells=t) (i : Nat) :
    Ready d (run x (t*i)) := by
  induction i with
  | zero => simpa [Rule30.run] using a
  | succ i ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih.advance ht hw).2.1

theorem recurrent (d : Tile) (q : Bool) (ht : d.ticks=t) (hw : d.cells=t) (i : Nat) :
    let x := constant d q
    let y := run x (t*i)
    d.Observed y ∧ y 1=true ∧ run x (t*(i+1)) 0=d.act (y 0) := by
  have h := (start d q).live ht hw i
  have a := h.advance ht hw
  dsimp only
  rw [Nat.mul_succ,run_add]
  exact ⟨a.1,h.2,a.2.2⟩

end Rule30.Two.Feedback.Five.Guarded
