import Rule30.CompassPerchSight

/-!
At every sufficiently late candidate singleton the same positive
pair of words appears, whether or not that candidate has a genuine
visit. The complete history qualification in Sight matters.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Queue (panel launch skip)
open Ruler (frame)
open CTS (Program)
open Plan (Target)

def origin (p : Program) (w : Word) := launch (index p w 0) w
def candidate (p : Program) (w : Word) (i t : Nat) :=
  origin p w+t=launch (index p w i) [true]
def date (p : Program) (w : Word) (i : Nat) :=
  launch (index p w i) [true]-origin p w

theorem within (p : Program) (w : Word) (i : Nat) (h : w.length≤i) :
    candidate p w i (date p w i) := by
  apply Nat.add_sub_of_le
  apply Nat.le_trans (Queue.range ..).2
  rw [Queue.formula]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit index;omega))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem inject (j : Nat) (v : Word) : launch j v=launch j [true] ↔ v=[true] := by
  constructor
  · intro h
    rw [Queue.formula,Queue.formula] at h
    have y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
    change Queue.body v+1=7 at y
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [Queue.body] at y
      cases b
      · simp [Bool.toNat] at y;omega
      cases v
      · rfl
      simp [Queue.body,Bool.toNat] at y;omega
  rintro rfl
  rfl

variable {p : Program} {w : Word} {i t : Nat}

theorem honest (h : Visit p w i t) :
    candidate p w i t ↔ (current p w i).tape=[true] := by
  rw [candidate,origin,(linked h).2.2,inject]

theorem clock (h : candidate p w i t) :
    stamp p w+whenAt p w i t=(panel p).P*(2^(index p w i)*10) := by
  rw [stamp,whenAt,←Nat.mul_add,←Nat.add_assoc]
  unfold candidate origin at h
  rw [h,Queue.formula,skip,if_neg (by decide : ¬false=true),Nat.pow_succ]
  rw [show Queue.body [true]=6 by rfl]
  congr 1;omega

theorem picture (h : candidate p w i t) :
    look p w i t=(board p w).row (age (index p w i) [true]) := by
  let s := board p w
  have y : view p w t=s.deck (index p w i) [true] := by
    rw [view,encoded,ready,Queue.Splice.deck,Queue.Splice.deck]
    unfold candidate origin at h
    rw [←h,s.add]
    rfl
  have z : look p w i t=(panel p).after (view p w t) (skip (index p w i) false) := by
    change (panel p).after ((code p).row w) (t+_)=_
    rw [Queue.Panel.plus];rfl
  rw [z,y,age,s.add]
  rfl

theorem unqualified (h : candidate p w i t) :
    hit ((code p).row w) (whenAt p w i t) (ray p w i) := by
  rw [hit_iff]
  change Joint (look p w i t) _
  rw [picture h]
  exact (edge _ (tail p w) _ [true] (covered p w i)).on

theorem copies (p : Target) (w : Word) (N : Nat) :
    ∃ i t, N<i ∧ i%p.prog.size=p.mark.val ∧ candidate p.prog w i t ∧
      hit ((code p.prog).row w) (whenAt p.prog w i t) (ray p.prog w i) := by
  let i := p.prog.size*(N+w.length+1)+p.mark.val
  have a : N+w.length+1≤p.prog.size*(N+w.length+1) :=
    Nat.le_mul_of_pos_left _ p.prog.positive
  have h := within p.prog w i (by unfold i;omega)
  refine ⟨i,_,by unfold i;omega,?_,h,unqualified h⟩
  unfold i
  rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt p.mark.isLt]

end Rule30.Rotor.Front.Pair.Compass.Perch
