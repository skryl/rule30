import Rule30.CompassBellCrestTempoFieldCarryArcoFlags

/-! A three-step cursor triggered by raw cells. No phase counter is supplied to the moving reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


open Trill (Cursor)

def guide (r : Nat → Row) : Nat → Cursor
  | 0 => ⟨0,0⟩
  | t+1 => Trill.advance (guide r t) (r t)

def place (k t : Nat) : Cursor :=
  ⟨3*↑k+↑(t-27 : Nat),if 27<t then 30-t else 0⟩

def point (r : Nat → Row) (t : Nat) := view (r t) (guide r t).site
def seen (r : Nat → Row) (t : Nat) := (guide r t).pending=0 ∧ header (point r t)≠0

def Read (r : Nat → Row) (t : Nat) (a b : Bool) :=
  seen r t ∧ selector (point r t)=a ∧
    point r (t+delay a) 0=b ∧ point r (t+delay a) (report a)=(a&&b)

variable {r : Nat → Row} {s a b : Bool} {t k j : Nat}

theorem rest (k : Nat) (l : t≤27) : place k t=⟨3*↑k,0⟩ := by
  simp [place,show t-27=0 by omega,show ¬27<t by omega]

theorem portion (h : Ready r) (k : Nat) (z : guide r (30*k)=place k 0)
    (l : t≤30) : guide r (30*k+t)=place k t := by
  induction t with
  | zero => exact z
  | succ t ih =>
    rw [←Nat.add_assoc,guide,ih (by omega)]
    by_cases u : 27<t
    · rcases show t=28 ∨ t=29 by omega with rfl|rfl
      all_goals simp [Trill.advance,place]
      all_goals omega
    have p := (h k t (by omega)).2
    rw [camera] at p
    rw [rest _ (by omega),Trill.advance]
    simp only [Nat.lt_irrefl,if_false,p,decide_eq_true_eq]
    by_cases q : t=27
    · subst t
      simp [place]
    rw [if_neg q,rest _ (by omega)]

theorem path (h : Ready r) (k : Nat) (l : t≤30) :
    guide r (30*k+t)=place k t := by
  apply portion h _ _ l
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,portion h k ih (by omega),rest _ (t:=0) (by decide)]
    simp [place]
    omega

theorem viewAt (h : Ready r) (k : Nat) (l : t≤27) :
    point r (30*k+t)=camera r k t := by
  rw [point,path h k (by omega),rest _ l,camera]

theorem starts (h : Ready r) (k : Nat) (l : t<30) :
    seen r (30*k+t) ↔ t=0 ∨ t=11 ∨ t=15 := by
  rw [seen,path h k (by omega)]
  by_cases u : t≤27
  · rw [rest _ u,viewAt h k u,(h k t l).1,and_iff_right rfl,which]
    split <;> first | omega | split <;> first | omega | split <;> omega
  simp only [place,if_pos (show 27<t by omega)]
  omega

theorem PairAt.observed (p : PairAt r k (slot j) a b) (h : Ready r) (l : j<3) :
    Read r (30*k+slot j) a b := by
  have u := (known j l).1
  have d := Carry.date a
  rw [Read,seen,path h k (by omega),rest _ (by omega),and_iff_right rfl,
    viewAt h k (by omega),Nat.add_assoc,viewAt h k (by omega)]
  exact p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
