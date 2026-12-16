import Rule30.TrackChimeFrostGridRule

/-! Startup follows the two preloaded finite chains. The rightmost
blank pulses every tick. No post-start schedule is supplied. -/
namespace Rule30.TrackChime.Frost.Grid
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

def place (u t : Nat) : Int := ↑t+2*↑(origin p w-u:Nat)
def index (u t : Nat) := t+(origin p w-u)

theorem exterior (t : Nat) (x : Int) (l : ↑t+2*↑(origin p w)<x) :
    (inRow p w t x).post=none := by
  induction t generalizing x with
  | zero => change (seed p w x).post=none;rw [tails _ _ _ (.inr (by omega))];rfl
  | succ t ih => simp only [next,rule,ih (x-1) (by omega),feed]

omit layout in
theorem startupAt (u : Nat) (l : u≤origin p w) :
    startup p w (place p w u 0)=
      (if u=origin p w then none else load p w u (index p w u 0),input p w u (index p w u 0)) := by
  let x := place p w u 0
  have a : 0≤x ∧ x≤2*↑(origin p w) ∧ x%2=0 := by unfold x place;omega
  have b : x.toNat/2=index p w u 0 := by unfold index x place;omega
  have c : origin p w-index p w u 0=u := by unfold index;omega
  have d : index p w u 0=0 ↔ u=origin p w := by unfold index;omega
  rw [startup,if_pos a]
  simp only [←show x=place p w u 0 from rfl,b,c,d]

theorem rails (t u : Nat) (l : u≤origin p w) :
    (inRow p w t (place p w u t)).wires=input p w u (index p w u t) ∧
    (u<origin p w → (inRow p w t (place p w u t)).post=load p w u (index p w u t)) := by
  induction t generalizing u with
  | zero =>
    change (seed p w _).wires=_ ∧ (_ → (seed p w _).post=_)
    simp only [seed,startupAt p w u l]
    exact ⟨True.intro,fun h => if_neg (by omega)⟩
  | succ t ih =>
    have b : place p w u (t+1)-1=place p w u t := by unfold place;omega
    constructor
    · rw [next,rule]
      cases u with
      | zero =>
        have a : ↑t+2*↑(origin p w)<place p w 0 (t+1)+1 := by unfold place;omega
        simp only [exterior p w _ _ a,feed]
        rfl
      | succ u =>
        have a : place p w (u+1) (t+1)+1=place p w u t := by unfold place;omega
        have c : index p w (u+1) (t+1)=index p w u t := by unfold index;omega
        have v := ih u (by omega)
        simp only [a,v.1,v.2 (by omega),feeding,c]
    intro f
    have d : index p w u (t+1)=index p w u t+1 := by unfold index;omega
    have v := ih u l
    simp only [next,rule,b,v.1,v.2 f,feeding,d]

theorem wired (t : Nat) :
    (inRow p w t ↑t).wires=input p w (origin p w) t := by
  simpa only [place,index,Nat.sub_self,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    using (rails p w t (origin p w) (Nat.le_refl _)).1

theorem start (t : Nat) :
    (inRow p w t ↑t).letter=some (mail p w t 0) := by
  cases t with
  | zero => rfl
  | succ t =>
    have g := wired p w (t+1)
    simp only [next,rule] at g
    rw [next,rule]
    simp only [deliver,front,decide_eq_true (show ↑(t+1:Nat)-1=(t:Int) by omega),if_true,g]
    rfl

end Rule30.TrackChime.Frost.Grid
