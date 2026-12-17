import Rule30.TrackAcreShield

/-! In coordinates relative to the first cell of the fixed east
flank, one turn of the sheet undoes one inverse step. At depth d
west of the incoming command, equality at shallower depths makes
the XOR difference invariant under the next inverse step. -/
namespace Rule30.TrackAcre
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five
open Recurrent Routing.Op
set_option Elab.async false

def vista (m : Nat) (a : Bool) : Row := fun j =>
  if j-57*↑m<0 then sheet m a (j-57*↑m) else false
def near (m : Nat) (a : Bool) (d : Nat) := vista m a (-1-↑d)

private theorem three {x y : Row} (h : LeftEq x (slot false y)) :
    LeftEq (frame x 3) y := by
  have single {r z : Row} (p : LeftEq r ((Control.Dense.cmd (Five.code false)).load z)) :
      LeftEq (Recurrent.turn r) z := by
    have e : (Control.Dense.cmd (Five.code false)).Safe := Control.Dense.shielded (by decide +kernel)
    intro i hi
    have u := (readied e p).2 i hi
    change run r 13 (i+13-19)=_ at u
    rw [show i+13-19=i-6 by omega] at u
    exact u
  rw [show (3:Nat)=0+1+1+1 by rfl,frame_step,frame_step,frame_step,frame_zero]
  let f := (Control.Dense.cmd (Five.code false)).load
  have z : LeftEq x (f (f (f y))) := h
  exact single (single (single z))

theorem retract (m : Nat) (a : Bool) (k : Int) (h : k<0) :
    run (vista (m+1) a) 39 (k+39)=vista m a k := by
  let x : Row := fun i => if i<0 then sheet (m+1) a i else false
  have e : LeftEq x (slot false (sheet m a)) := fun _ l => if_pos l
  have q := three e (k-57*↑m) (by omega)
  change run x 39 (k-57*↑m-6*↑(3:Nat))=sheet m a (k-57*↑m) at q
  change run (fun j => x (j-57*↑(m+1:Nat))) 39 (k+39)=_
  rw [translate,show k+39-57*↑(m+1:Nat)=k-57*↑m-6*↑(3:Nat) by omega,q,
    vista,if_pos (by omega)]

theorem ring (m : Nat) (a : Bool) (j : Int) (l : 0≤j) (u : j<57*↑m) :
    vista m a j=Dwell.profile (j-57*↑m) := by
  rw [vista,if_pos (by omega),east_sheet _ _ _ (by unfold cutoff;omega) (by omega)]

theorem equal_east (m t : Nat) (a : Bool) (j : Int) (l : 17≤m) (e : 0≤j) (u : j<78) :
    vista (m+12238*t) a j=vista m a j := by
  rw [ring _ _ _ e (by omega),ring _ _ _ e (by omega),Dwell.profile,Dwell.profile,
    if_pos (by omega),if_pos (by omega),ground,ground,if_pos (by omega),if_pos (by omega)]
  apply congrArg (Nat.testBit Recurrent.ring)
  apply congrArg Int.toNat
  omega

theorem finite_edge (x y : Row) (k : Int)
    (h : ∀j,k<j → j≤k+78 → x j=y j) :
    (run x 39 (k+39) ^^ run y 39 (k+39))=(x k ^^ y k) := by
  let z : Row := fun i => if i≤k+78 then x i else y i
  have q : run z 39 (k+39)=run x 39 (k+39) := by
    apply light_cone
    intro j _ u
    exact if_pos (by omega)
  have e := edge z y 39 (k+39) (by
    intro i a
    unfold z
    split
    · exact h _ (by omega) (by assumption)
    rfl)
  rw [q,show k+39-↑(39:Nat)=k by omega,show z k=x k from if_pos (by omega)] at e
  exact e

theorem shift (m t d : Nat) (a : Bool) (l : 17≤m)
    (h : ∀j,j<d → near (m+1+12238*t) a j=near (m+1) a j) :
    (near (m+12238*t) a d ^^ near m a d)=(near (m+1+12238*t) a d ^^ near (m+1) a d) := by
  let k : Int := -1-↑d
  have f := finite_edge (vista (m+1+12238*t) a) (vista (m+1) a) k (by
    intro j p q
    by_cases u : j<0
    · have g := h (-1-j).toNat (by unfold k at p;omega)
      unfold near at g
      rwa [show (-1:Int)-↑(-1-j).toNat=j by omega] at g
    exact equal_east (m+1) _ _ _ (by omega) (by omega) (by unfold k at q;omega))
  rw [show m+1+12238*t=m+12238*t+1 by omega,retract _ _ _ (by unfold k;omega),
    retract _ _ _ (by unfold k;omega),show m+12238*t+1=m+1+12238*t by omega] at f
  exact f

end Rule30.TrackAcre
