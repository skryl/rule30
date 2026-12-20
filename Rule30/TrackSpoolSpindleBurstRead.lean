import Rule30.TrackSpoolSpindleBurstBoard

/-!
All scans are independent of the source data. The Y and Z streams
read fixed physical windows and concatenate only one-hot tags.
The source-side proof identifies exactly which lanes emitted them.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (retained select)
open Ruler (frame)
set_option maxHeartbeats 4000000

def scan (f : Row → Int → Word) (d : Int) (x : Row) (j : Int) : Nat → Word
  | 0 => []
  | n+1 => f x j++scan f d x (j+d) n

def Xword (P : Word) (x : Row) (j : Int) (n k r : Nat) :=
  scan Pass.readX (pitch P n) (frame x (14*k)) (axis j k) r
def Yword (P : Word) (x : Row) (j : Int) (n k r : Nat) :=
  scan Pass.readY (pitch P n) (frame x (14*k+7)) (axis j k-14) r
def onY (P : Word) (x : Row) (j : Int) (n r : Nat) :=
  scan (fun y i => Ytape y i P.length) (pitch P n) (frame x (14*n)) (axis j n) r
def onZ (P : Word) (x : Row) (j : Int) (n r : Nat) :=
  scan (fun y i => Ztape y i P.length) (pitch P n) (frame x (14*n)) (axis j n) r

def took (n i : Nat) : Word → Word
  | [] => []
  | a::w => (if 2^n∣i ∧ odd i n then [a] else [])++took n (i+1) w

variable {P w : Word} {x : Row} {j : Int} {i n k : Nat}

theorem Bank.bytes (h : Bank P x j n i w) (l : k≤n) :
    Xword P x j n k w.length=(retained k i w).flatMap input := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have c := (h.head.run l).1.read
    have f := ih h.tail
    rw [Xword] at f
    rw [Xword,List.length_cons,scan,c,Pass.readRec,
      show axis j k+pitch P n=axis (j+pitch P n) k by unfold axis;omega,f]

theorem Bank.records (h : Bank P x j n i w) (l : k<n) :
    Yword P x j n k w.length=(retained k i w).flatMap output := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have c := (h.head.lowY l).read
    have f := ih h.tail
    rw [Yword] at f
    rw [Yword,List.length_cons,scan,c,Pass.readRec,
      show axis j k-14+pitch P n=axis (j+pitch P n) k-14 by unfold axis;omega,f]

theorem Bank.write (h : Bank P x j n i w) :
    onY P x j n w.length=(retained n i w).flatMap (capture P) := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have c := h.head.high.1
    have f := ih h.tail
    rw [onY] at f
    rw [onY,List.length_cons]
    simp only [scan]
    rw [c,Pass.readRec,
      show axis j n+pitch P n=axis (j+pitch P n) n by unfold axis;omega,f]

theorem Bank.read (h : Bank P x j n i w) :
    onZ P x j n w.length=(took n i w).flatMap (result P) := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    have c := h.head.high.2
    have f := ih h.tail
    rw [onZ] at f
    rw [onZ,List.length_cons]
    simp only [scan]
    rw [c,took,List.flatMap_append,
      show axis j n+pitch P n=axis (j+pitch P n) n by unfold axis;omega,f]
    by_cases l : 2^n∣i <;> cases e : odd i n <;> simp [l,e,accept,Pass.printed,select]

theorem halve (k i : Nat) (w : Word) :
    took (k+1) (2*i) w=took k i (Track.thin w) := by
  have even (r : Nat) : 2^(k+1)∣2*r ↔ 2^k∣r := by
    rw [Nat.pow_succ']
    constructor
    · rintro ⟨v,e⟩
      rw [Nat.mul_assoc] at e
      exact ⟨v,by omega⟩
    rintro ⟨v,e⟩
    exact ⟨v,by rw [e,Nat.mul_assoc]⟩
  have skip (r : Nat) : ¬2^(k+1)∣2*r+1 := by
    intro h
    have e : 2∣2*r+1 := Nat.dvd_trans (by rw [Nat.pow_succ'];exact Nat.dvd_mul_right ..) h
    omega
  have parity (r : Nat) : odd (2*r) (k+1)=odd r k := by
    rw [odd,odd,Nat.pow_succ',Nat.mul_div_mul_left _ _ (by decide)]
  induction w using Track.thin.induct generalizing i with
  | case1 => rfl
  | case2 a => simp only [Track.thin,took,even,parity]
  | case3 a b w ih =>
    rw [Track.thin,took,took,took,if_neg (show ¬(2^(k+1)∣2*i+1 ∧ odd (2*i+1) (k+1)) from fun g => skip i g.1),List.nil_append,
      show 2*i+1+1=2*(i+1) by omega,ih]
    simp only [even,parity]

theorem alternating (i : Nat) (w : Word) :
    took 0 (2*i) w=Track.thin w.tail := by
  have drop (r : Nat) : odd (2*r) 0=false := by
    rw [odd,Nat.pow_zero,Nat.div_one,decide_eq_false (by omega)]
  have take (r : Nat) : odd (2*r+1) 0=true := by
    rw [odd,Nat.pow_zero,Nat.div_one,decide_eq_true (by omega)]
  induction w using Track.thin.induct generalizing i with
  | case1 => rfl
  | case2 a => simp [took,drop,Track.thin]
  | case3 a b w ih =>
    rw [took,took,show 2*i+1+1=2*(i+1) by omega,ih]
    simp only [drop,take,Nat.pow_zero,Nat.one_dvd,and_true,and_false,
      Bool.false_eq_true,↓reduceIte,List.nil_append,List.singleton_append,List.tail_cons]
    cases w <;> rfl

theorem chosen (n : Nat) (w : Word) :
    took n 0 w=Track.thin (retained n 0 w).tail := by
  induction n generalizing w with
  | zero => rw [Pass.kept];exact alternating 0 w
  | succ n ih =>
    have a := halve n 0 w
    have b := Pass.half n 0 w
    rw [Nat.mul_zero] at a b
    rw [a,b,ih]

theorem next (h : Bank P x j n 0 w) :
    onZ P x j n w.length=Weave.input
      ((Track.thin (retained n 0 w).tail).flatMap (Track.emit P)) := by
  rw [h.read,chosen,Weave.input,List.flatMap_assoc]
  rfl

end Rule30.TrackSpool.Spindle.Burst
