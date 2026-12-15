import Rule30.CompassBellCrestTempoFieldCarryTrillCode

/-! A local trigger starts a three-tick advance. The moving reader uses no period counter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


structure Cursor where
  site : Int
  pending : Nat

def advance (c : Cursor) (y : Row) : Cursor :=
  if 0<c.pending then ⟨c.site+1,c.pending-1⟩
  else if moveAt (view y c.site) then ⟨c.site+1,2⟩ else c

def follow (x : Row) : Nat → Cursor
  | 0 => ⟨-22,0⟩
  | t+1 => advance (follow x t) (run x (43+t))

def parked (k t : Nat) : Cursor :=
  ⟨-22+3*↑k+↑(t-27 : Nat),if 27<t then 30-t else 0⟩

variable {x : Row} {s : Bool} {t i : Nat}

theorem rest (k : Nat) (l : t≤27) : parked k t=⟨-22+3*↑k,0⟩ := by
  simp [parked,show t-27=0 by omega,show ¬27<t by omega]

theorem portion (h : Oak.Last x s) (k : Nat) (z : follow x (30*k)=parked k 0)
    (l : t≤30) : follow x (30*k+t)=parked k t := by
  induction t with
  | zero => exact z
  | succ t ih =>
    rw [←Nat.add_assoc,follow,ih (by omega)]
    by_cases u : 27<t
    · rcases show t=28 ∨ t=29 by omega with rfl|rfl
      all_goals simp [advance,parked]
      all_goals omega
    have p := (switches h k (show t<30 by omega)).1
    rw [block, Nat.add_assoc] at p
    rw [rest _ (by omega),advance]
    simp only [Nat.lt_irrefl,if_false,p,decide_eq_true_eq]
    by_cases q : t=27
    · subst t
      simp [parked]
    rw [if_neg q,rest _ (by omega)]

theorem path (h : Oak.Last x s) (k : Nat) (l : t≤30) :
    follow x (30*k+t)=parked k t := by
  apply portion h _ _ l
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,portion h k ih (by omega),rest _ (t:=0) (by decide)]
    simp [parked]
    omega

def point (x : Row) (t : Nat) := view (run x (43+t)) (follow x t).site
def seen (x : Row) (t : Nat) :=
  (follow x t).pending=0 ∧ launchAt (point x t)=true

theorem atRest (h : Oak.Last x s) (k : Nat) (l : t≤27) :
    point x (30*k+t)=block x k t := by
  rw [point,path h k (by omega),rest _ l,block,Nat.add_assoc]

theorem flags (h : Oak.Last x s) (k : Nat) (l : t<30) :
    seen x (30*k+t) ↔ t=4 ∨ t=11 ∨ t=15 := by
  rw [seen,path h k (by omega)]
  by_cases u : t≤27
  · rw [rest _ u,atRest h k u,(switches h k l).2,decide_eq_true_eq]
    exact and_iff_right rfl
  simp only [parked,if_pos (show 27<t by omega)]
  omega

def Read (x : Row) (t : Nat) (a b : Bool) :=
  seen x t ∧ point x t 0=a ∧
    point x (t+delay a) (-↑(4-delay a : Nat))=b ∧
    point x (t+delay a) (-↑(10-delay a : Nat))=(a&&b)

theorem moving (h : Oak.Last x s) (k : Nat) (l : i<3) :
    Read x (30*k+slot i) (first s i) (second i) := by
  have u : slot i=4 ∨ slot i=11 ∨ slot i=15 := by unfold slot;split <;> first | omega | (split <;> omega)
  have d := Carry.date (first s i)
  rw [Read,flags h k (by omega),and_iff_right u,atRest h k (by omega),Nat.add_assoc,atRest h k (by omega)]
  simpa only [sample,Int.natCast_zero,Int.neg_zero] using (pairs h k l).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
