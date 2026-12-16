import Rule30.MovingReelMarchTripleLine
import Rule30.Cascade

/-! A 52-cell western signature with no extension to a complete
travelling wave of speed −13 per 26 ticks. The adaptive check drops
only one cell at the east edge when it sees a masking high. -/
namespace Rule30.Coupler.Archive
open Center.Reverse (word short crop tail)
open Center (word_bit)
open MovingReel.March (station position)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Watched.Control.Motion.Vault.Ray (hop hop_bit nextWidth)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v p : Nat}

def mark : Nat := 0x43b09fae2670

def move : Nat → Nat → Nat → Nat × Nat
  | 0,n,w => (n,w)
  | t+1,n,w => move t (nextWidth n w) (hop w)

def possible (n w : Nat) : Bool :=
  let r := move 26 n w
  let m := min (n-39) r.1
  decide (r.2%2^m=(w >>> 39)%2^m)

def blocks : Nat → Nat → Nat → Bool
  | 0,n,w => !possible n w
  | k+1,n,w => if possible n w then blocks k (n+1) w && blocks k (n+1) (w+2^n)
      else true


def Segment (x : Row) (a : Int) (n w : Nat) := ∀j<n,x (a+j)=w.testBit j

theorem beginSeg (x : Row) (a : Int) (n : Nat) : Segment x a n (word x a n) :=
  fun _ l => (word_bit _ _ l).symm

theorem advance (e : Segment x a n v) : Segment (step x) (a+1) (nextWidth n v) (hop v) := by
  intro r l
  unfold nextWidth at l
  rw [step,hop_bit,show a+1+↑r-1=a+↑r by omega,show a+1+↑r=a+↑(r+1:Nat) by omega,
    e _ (by split at l <;> omega),e _ (by split at l <;> omega)]
  by_cases d : r+2<n
  · rw [show a+↑(r+1:Nat)+1=a+↑(r+2:Nat) by omega,e _ d]
  split at l
  · rename_i z
    rw [show r+1=n-1 by omega,z]
    simp [localRule]
  omega

theorem moved (e : Segment x a n v) (t : Nat) :
    Segment (run x t) (a+t) (move t n v).1 (move t n v).2 := by
  induction t generalizing x a n v with
  | zero => simpa [move,run] using e
  | succ t ih =>
    rw [move,show t+1=1+t by omega,run_add,show a+↑(1+t:Nat)=a+1+↑t by omega]
    exact ih (advance e)

def Travels (x : Row) := ∀i≤60,run x 26 (i-13)=x i

theorem compatible (h : Travels x) (l : n≤107) : possible n (word x (-52) n)=true := by
  have e := moved (beginSeg x (-52) n) 26
  rw [possible]
  rw [decide_eq_true_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases d : j<min (n-39) (move 26 n (word x (-52) n)).1
  · rw [decide_eq_true d,Bool.true_and,Bool.true_and,←e _ (by omega),Center.word_bit _ _ (by omega),
      show (-52:Int)+↑(26:Nat)+↑j=(-52:Int)+↑(39+j:Nat)-13 by omega,h _ (by omega)]
  rw [decide_eq_false d,Bool.false_and,Bool.false_and]

theorem blockedNone (h : Travels x) (l : n+k≤107) :
    blocks k n (word x (-52) n)=false := by
  induction k generalizing n with
  | zero => rw [blocks,compatible h (by omega)];rfl
  | succ k ih =>
    rw [blocks,compatible h (by omega),if_pos rfl]
    have q := ih (n:=n+1) (by omega)
    have m := short x (-52) (n+1)
    rw [Nat.pow_succ] at m
    have c := crop x (-52) n
    by_cases u : word x (-52) (n+1)<2^n
    · rw [Nat.mod_eq_of_lt u] at c
      rw [c] at q
      rw [q,Bool.false_and]
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at c
    rw [show word x (-52) (n+1)=word x (-52) n+2^n by omega] at q
    rw [q,Bool.and_false]

theorem signature (e : Drive.West x Triple.loop) : word x (-52) 52=mark := by
  have d : Echo.Agree (Drive.field Triple.loop)
      (Echo.route (Triple.passes 4) (fun _=>false)) 52 := by
    rw [Triple.fixed 4]
    exact Echo.through (k:=0) (fun i l m=>by omega) _
  rw [Center.words_equal (y:=Echo.route (Triple.passes 4) (fun _=>false)) (b:=-52)
    (fun i l => (e _ (by omega)).trans (d _ (by omega) (by omega)))]
  decide +kernel

end Rule30.Coupler.Archive
