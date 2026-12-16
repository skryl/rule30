import Rule30.TrackChimeFrostStripRule

/-! Control enters entirely from binary framing. Neither stage
addresses nor the total number of stages are supplied to the rule. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def place (u t : Nat) : Int := ↑t+2*↑(span p w-u:Nat)
def index (u t : Nat) := t+(span p w-u)

theorem initialTip (x : Int) :
    ((!here (raw p w) x) && here (raw p w) (x+32))=decide (x=0) := by
  apply Bool.eq_iff_iff.mpr
  have h := widthPos p w
  have e : span p w=16*blocks p w := rfl
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,marker,decide_eq_true_eq]
  omega

theorem front (t : Nat) (x : Int) : (running p w t x).1.tip=decide (x=↑t) := by
  induction t generalizing x with
  | zero =>
    change (seed p w x).1.tip=_
    simp only [seed,decoded,initialTip,Int.natCast_zero]
  | succ t ih => simp only [next,rule,ih,show x-1=↑t ↔ x=↑(t+1:Nat) by omega]

theorem loading (u : Nat) (l : u<span p w) :
    (seed p w (place p w u 0)).2=stored p w u (index p w u 0) := by
  let x := place p w u 0
  have m : x=2*↑(span p w-u:Nat) := by unfold x place;omega
  have b : span p w=16*blocks p w := rfl
  have a : here (raw p w) x=true ↔ u%16=0 := by rw [marker];omega
  rw [seed,decoded,stored,clean _ _ _ _ (by unfold index;omega)]
  change (if here (raw p w) x then some (!here (raw p w) (x+32),ready (get (raw p w) x)) else none)=_
  by_cases g : u%16=0
  · have e : (!here (raw p w) (x+32))=decide (u=0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,marker,decide_eq_true_eq]
      omega
    rw [if_pos (a.mpr g),if_pos g,e,command _ _ _ (a.mpr g),
      show blocks p w-x.toNat/32=u/16 by omega]
  rw [if_neg g,if_neg (mt a.mp g)]

theorem rails (t u : Nat) (l : u≤span p w) :
    (u≠0 → (running p w t (place p w u t)).1.wires=signal p w u (index p w u t)) ∧
    (u<span p w → (running p w t (place p w u t)).2=stored p w u (index p w u t)) := by
  induction t generalizing u with
  | zero =>
    constructor
    · intro y
      rw [early p w u _ (by unfold index;omega)]
      rfl
    exact loading p w u
  | succ t ih =>
    have f (j : Nat) (e : j<span p w) :
        let v := running p w t (place p w j t)
        feed v.2 v.1.wires=(stored p w j (index p w j t+1),signal p w (j+1) (index p w j t)) := by
      dsimp only
      have k := ih j (by omega)
      rw [k.2 e]
      exact advance p w _ _ _ (by unfold index;omega) k.1
    constructor
    · intro h
      cases u with
      | zero => contradiction
      | succ u =>
        have a : place p w (u+1) (t+1)+1=place p w u t := by unfold place;omega
        have b : index p w (u+1) (t+1)=index p w u t := by unfold index;omega
        simp only [next,rule,a,f u (by omega),b]
    intro h
    have a : place p w u (t+1)-1=place p w u t := by unfold place;omega
    have b : index p w u (t+1)=index p w u t+1 := by unfold index;omega
    simp only [next,rule,a,f u h,b]

theorem wired (t : Nat) (l : 0<t) :
    (running p w t ↑t).1.wires=Grid.input p (tape p w) (origin p (tape p w)) t := by
  have h := (rails p w t (span p w) (Nat.le_refl _)).1 (Nat.ne_of_gt (widthPos p w))
  simp only [place,index,Nat.sub_self,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at h
  exact h.trans (output p w _ l)

end Rule30.TrackChime.Frost.Strip
