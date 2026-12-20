import Rule30.TrackSpoolSpindlePassBoard

/-!
The observer scans slots in their original order. It keeps a
literal X byte or Y record exactly when one of its two physical
command sites is high. No divisibility test or lane mask is used
by the observer.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxHeartbeats 3500000

def retained (k : Nat) (i : Nat) : Word → Word
  | [] => []
  | a::w => (if 2^k∣i then [a] else [])++retained k (i+1) w

def scan (f : Row → Int → Word) (x : Row) (j : Int) (n : Nat) : Nat → Word
  | 0 => []
  | r+1 => f x j++scan f x (j+pitch n) n r

def Xword (x : Row) (j : Int) (n k r : Nat) :=
  scan readX (frame x (14*k)) (axis j k) n r
def Yword (x : Row) (j : Int) (n k r : Nat) :=
  scan readY (frame x (14*k+7)) (axis j k-14) n r

variable {x : Row} {j : Int} {i n k : Nat} {w : Word}

theorem readRec (f : Bool → Word) (k i : Nat) (a : Bool) (w : Word) :
    (retained k i (a::w)).flatMap f=
      printed f (select i k a)++(retained k (i+1) w).flatMap f := by
  rw [retained,select]
  split <;> simp [printed]

theorem Bank.bytes (h : Bank x j n i w) (l : k≤n) :
    Xword x j n k w.length=(retained k i w).flatMap input := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have c := (h.head.run l).1.read
    have f := ih h.tail
    rw [Xword] at f
    rw [Xword,List.length_cons,scan,c,readRec,
      show axis j k+pitch n=axis (j+pitch n) k by unfold axis;omega,f]

theorem Bank.records (h : Bank x j n i w) (l : k<n) :
    Yword x j n k w.length=(retained k i w).flatMap output := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have c := (h.head.literal l).2.1.read
    have f := ih h.tail
    rw [Yword] at f
    rw [Yword,List.length_cons,scan,c,readRec,
      show axis j k-14+pitch n=axis (j+pitch n) k-14 by unfold axis;omega,f]

theorem kept (i : Nat) (w : Word) : retained 0 i w=w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => simp [retained,ih]

theorem half (k i : Nat) (w : Word) :
    retained (k+1) (2*i) w=retained k i (Track.thin w) := by
  have even (r : Nat) : 2^(k+1)∣2*r ↔ 2^k∣r := by
    rw [Nat.pow_succ']
    constructor
    · rintro ⟨v,e⟩
      rw [Nat.mul_assoc] at e
      exact ⟨v,by omega⟩
    rintro ⟨v,e⟩
    exact ⟨v,by rw [e,Nat.mul_assoc]⟩
  have odd (r : Nat) : ¬2^(k+1)∣2*r+1 := by
    intro h
    have e : 2∣2*r+1 := Nat.dvd_trans (by rw [Nat.pow_succ'];exact Nat.dvd_mul_right ..) h
    omega
  induction w using Track.thin.induct generalizing i with
  | case1 => rfl
  | case2 a => simp only [Track.thin,retained,even]
  | case3 a b w ih =>
    rw [Track.thin,retained,retained,retained,if_neg (odd i),List.nil_append,
      show 2*i+1+1=2*(i+1) by omega,ih]
    simp only [even]

theorem turn (k : Nat) (w : Word) :
    retained (k+1) 0 w=Track.thin (retained k 0 w) := by
  induction k generalizing w with
  | zero =>
    have y := half 0 0 w
    rw [Nat.mul_zero,kept] at y
    rw [y,kept]
  | succ k ih =>
    have y := half (k+1) 0 w
    have z := half k 0 w
    rw [Nat.mul_zero] at y z
    rw [y,z,ih]

theorem sizeRetained (k m : Nat) (w : Word) (l : w.length=2^k*m) :
    (retained k 0 w).length=m := by
  induction k generalizing m with
  | zero => simpa [kept] using l
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at l
    rw [turn,Track.thin_length,ih (2*m) l]
    omega

end Rule30.TrackSpool.Spindle.Pass
