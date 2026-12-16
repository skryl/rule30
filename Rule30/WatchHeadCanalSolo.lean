import Rule30.WatchHeadCanalUnisonResult

/-! One raw contact for occupied versus empty at a canonical
launch. Two phase choices at address k consume only bits
3k+1 and 3k+2 and preserve all earlier contact values. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
open Fast (Clock)
open Compass.Pulse (Word)
open Flare.Focus (age aged location)

variable (q : Clock)

def pin (k : Nat) := q.tap (3*k+2)
def m (k : Nat) := 2^(3*k+1)
def bit (k t : Nat) := q.row (t+2^(3*k)) (pin q k)
def clear (k t : Nat) := bit q k t=false ∧ bit q k (t+m k)=false

def align (k t : Nat) :=
  let s := if bit q k t == bit q k (t+m k) then t else t+m k
  if bit q k s then s+2^(3*k+2) else s

theorem flip (k t : Nat) :
    bit q k (t+2^(3*k+2))=(!bit q k t) := by
  rw [bit,bit,Nat.add_right_comm]
  exact Bool.eq_not_of_ne (q.front _ _).1

theorem align_clear (k t : Nat) : clear q k (align q k t) := by
  have e : bit q k (t+m k+m k)=(!bit q k t) := by
    rw [Nat.add_assoc,←Nat.mul_two,m,←Nat.pow_succ]
    exact flip q k t
  rw [align]
  split
  · rename_i g
    rw [beq_iff_eq] at g
    split
    · rename_i h
      rw [clear,flip,Nat.add_right_comm _ (2^(3*k+2)),flip,←g,h];decide
    rename_i h
    rw [clear,←g,Bool.eq_false_iff.mpr h];decide
  rename_i g
  rw [beq_iff_eq] at g
  have l := Bool.eq_not_of_ne g
  split
  · rename_i h
    rw [clear,flip,Nat.add_right_comm _ (2^(3*k+2)),flip,e,l,h];decide
  rename_i h
  rw [clear,e,l,Bool.eq_false_iff.mpr h];decide

def offset : Nat → Nat
  | 0 => 0
  | k+1 => align q k (offset k)

theorem bounded (k : Nat) : offset q k<2^(3*k) := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    rw [offset,align,Nat.mul_succ,Nat.pow_add 2 (3*k) 3]
    dsimp only [m]
    rw [Nat.pow_add _ _ 2,Nat.pow_succ _ (3*k)]
    split <;> split <;> omega

theorem adjust (k t : Nat) (i : Int) (l : q.tap (3*k+1)<i) :
    q.row (align q k t) i=q.row t i := by
  have u : q.row (t+m k) i=q.row t i := (q.front _ _).2 i l
  have v (s : Nat) : q.row (s+2^(3*k+2)) i=q.row s i :=
    (q.front _ _).2 i (Int.lt_trans (q.decrease _) l)
  rw [align]
  split <;> split <;> simp only [v,u]

theorem settled {n r : Nat} (h : n≤r) (i : Int) (l : q.tap (3*n+1)<i) :
    q.row (offset q r) i=q.row (offset q n) i := by
  induction r with
  | zero => rw [show n=0 by omega]
  | succ r ih =>
    by_cases e : n=r+1
    · rw [e]
    have g : q.tap (3*r+1)<i := by
      by_cases f : n=r
      · rwa [←f]
      exact Int.lt_trans (q.decreasing (by omega : 3*n+1<3*r+1)) l
    rw [offset,adjust q _ _ i g,ih (by omega)]

def finite (n : Nat) := Flare.Focus.age q (offset q n)
def Ready (k : Nat) := clear q k 0

theorem tuned {n k : Nat} (l : k<n) : Ready (finite q n) k := by
  have g (i : Int) (h : pin q k≤i) :=
    settled q (show k+1≤n by omega) i
      (Int.lt_of_lt_of_le (q.decreasing (show 3*k+2<3*(k+1)+1 by omega)) h)
  have p (s : Nat) : bit (finite q n) k s=bit q k (offset q (k+1)+s) := by
    unfold pin at g
    rw [bit,bit,pin,finite,Flare.Focus.location,Flare.Focus.aged,q.add,
      Ruler.same g _ _ (Int.le_refl _),←q.add,Nat.add_assoc,pin]
  rw [Ready,clear,p,p,Nat.add_zero,Nat.zero_add]
  exact align_clear q k (offset q k)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
