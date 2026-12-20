import Rule30.LampStopEchoInstall
import Rule30.Locality

/-!
A single fixed column suffices. The unbroken trace has period
1,896 where the western pitch 632 meets a twelve-tick drive.
If the detector column stayed on this trace, locality would force
the whole western half-line to stay on it too.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

variable {x y : Row} {i j : Int} {w B t : Nat}

def reference (w : Nat) := HiddenTile.Fir.view Post.forever (↑w-36)
def Break (x : Row) (j : Int) (t : Nat) :=
  Rule30.run x (t+1896) j≠Rule30.run x t j

theorem sameWest (h : drop (western x) w=stock) (l : i≤ -↑w) :
    x i=reference w i := by
  have q := congrFun h (-i-↑w).toNat
  rw [drop,western,show -↑(w+(-i-↑w).toNat:Nat)=i by omega] at q
  rw [q,reference,HiddenTile.Fir.view,
    show ↑w-36+i= -↑(36+(-i-↑w).toNat:Nat) by omega]
  exact (Post.commonWest none _).symm

theorem pitch (i : Int) (l : i≤ -36) : Post.forever (i-1896)=Post.forever i := by
  let r := (-i-36).toNat
  have h := Post.commonWest none (r+632+632+632)
  rw [Post.init,show -↑(36+(r+632+632+632):Nat)=i-1896 by unfold r;omega,
    Echo.period,Echo.period,Echo.period] at h
  have q := Post.commonWest none r
  rw [Post.init,show -↑(36+r:Nat)=i by unfold r;omega] at q
  exact h.trans q.symm

theorem phase (t : Nat) (i : Int) :
    Rule30.run Post.forever t i=
      Rule30.run Post.forever (t%12) (i-12*↑(t/12:Nat)) := by
  have h (k u : Nat) : frame Post.forever (u+12*k)=frame Post.forever u := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,Post.clock,ih]
  have e := congrFun (h (t/12) (t%12)) (i-↑t)
  rw [show t%12+12*(t/12)=t by omega,Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show i-↑t+↑(t%12:Nat)=i-12*↑(t/12:Nat) by omega] at e
  exact e

theorem clock (t : Nat) (i : Int) (l : i≤ -47) :
    Rule30.run Post.forever (t+1896) i=Rule30.run Post.forever t i := by
  rw [phase,phase t,
    show (t+1896)%12=t%12 by omega,
    show i-12*↑((t+1896)/12:Nat)=(-1896:Int)+(i-12*↑(t/12:Nat)) by omega]
  change HiddenTile.Fir.view (Rule30.run Post.forever (t%12)) (-1896) _=_
  rw [←HiddenTile.Fir.view_run]
  apply Rule30.light_cone
  intro j _ b
  rw [HiddenTile.Fir.view,show (-1896:Int)+j=j-1896 by omega]
  exact pitch _ (by omega)

theorem referenceClock (w : Nat) (j : Int) (l : j+↑w≤ -11) (t : Nat) :
    ¬Break (reference w) j t := by
  rw [Break,reference,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,
    HiddenTile.Fir.view,HiddenTile.Fir.view,clock _ _ (by omega)]
  simp

theorem referenceStill (w t : Nat) (i : Int) : ¬Fires (Rule30.run (reference w) t) i := by
  rw [reference,HiddenTile.Fir.view_run,Fires,Ruler.frame,Ruler.frame,
    HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,
    HiddenTile.Fir.view,HiddenTile.Fir.view,←Int.add_assoc,←Int.add_assoc]
  have h := forever t (↑w-36+i)
  rw [Fires,Ruler.frame,Ruler.frame] at h
  simpa only [Int.add_assoc] using h

theorem follows (h : ∀i,i≤j → x i=y i)
    (p : ∀u,u≤t → Rule30.run x u j=Rule30.run y u j) :
    ∀i,i≤j → Rule30.run x t i=Rule30.run y t i := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have a := ih (fun u e=>p u (by omega))
    intro i l
    by_cases g : i=j
    · subst i;exact p _ (by omega)
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,a _ (by omega),a _ l,a _ (by omega)]

theorem escape (h : drop (western x) w=stock) (l : j+↑w≤0)
    (f : Fires (Rule30.run x t) (j-25)) :
    ∃u,u≤t ∧ Rule30.run x u j≠Rule30.run (reference w) u j := by
  apply Classical.byContradiction
  intro a
  have p := follows (x:=x) (y:=reference w) (t:=t) (j:=j)
    (fun i v=>sameWest h (by omega))
    (fun u q=>Classical.byContradiction (fun e=>a ⟨u,q,e⟩))
  have q (i : Int) (g : i+24≤j) :
      frame (Rule30.run x t) 12 i=frame (Rule30.run (reference w) t) 12 i := by
    rw [Ruler.frame,Ruler.frame]
    exact Rule30.light_cone (fun k _ z=>p k (by omega))
  apply referenceStill w t (j-25)
  rw [Fires,q _ (by omega),q _ (by omega),p _ (by omega),p _ (by omega)] at f
  exact f

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
