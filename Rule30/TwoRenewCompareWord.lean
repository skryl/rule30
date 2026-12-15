import Rule30.TwoRenewCompareQuiet
import Rule30.TwoRenewCompareWire

/-!
An equality comparison on n independent bit pairs followed by
a single fixed latch command. Both positive and negative runs
use 130*n+26 ticks, with precisely one possible marker tick.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five (Device State)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once (pulse)
open Recurrent (frame)

def equal (a b : Nat) : Nat → Bool
  | 0 => true
  | n+1 => equal a b n && (a.testBit n == b.testBit n)

def word (a b : Nat) : Nat → Device
  | 0 => Device.skip
  | n+1 => (word a b n).seq (bitGate (a.testBit n) (b.testBit n))

def finish := (Test.mk true true).gate
def compareAt (a b n : Nat) := (word a b n).seq finish
def width (b : Nat) := if b=0 then 0 else b.log2+1
def stride (n : Nat) := 10*n+2

theorem fits (b : Nat) : b<2^width b := by
  by_cases h : b=0
  · subst b;decide
  rw [width,if_neg h,←Nat.log2_lt h]
  omega

theorem equal_bits (a b n : Nat) :
    equal a b n=true ↔ ∀ i, i<n → a.testBit i=b.testBit i := by
  induction n with
  | zero => simp [equal]
  | succ n ih =>
    rw [equal,Bool.and_eq_true,ih,beq_iff_eq]
    constructor
    · rintro ⟨e,p⟩ i l
      by_cases d : i=n
      · exact d.symm ▸ p
      exact e i (by omega)
    intro h
    exact ⟨fun i l => h i (by omega),h n (by omega)⟩

theorem exact_eq {a b n : Nat} (u : a<2^n) (v : b<2^n) :
    equal a b n=true ↔ a=b := by
  rw [equal_bits]
  refine ⟨fun e => Nat.eq_of_testBit_eq fun i => ?_,by intro h;rw [h];simp⟩
  by_cases h : i<n
  · exact e i h
  have w : 2^n≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u w),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v w)]

theorem cost (a b n : Nat) : (word a b n).cost=10*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,Device.cost_seq,ih,bit_cost,Nat.mul_succ]

theorem effect (a b n : Nat) (w v : Bool) :
    (word a b n).action (level w v)=level w (v && equal a b n) := by
  induction n with
  | zero => rw [equal,Bool.and_true];rfl
  | succ n ih => rw [word,Device.apply_seq,ih,bit_law,equal,Bool.and_assoc]

theorem quiet (a b n : Nat) : Quiet (word a b n) := by
  induction n with
  | zero => exact fun _ t h => False.elim (Nat.not_lt_zero t h)
  | succ n ih => exact Quiet.seq ih (bit_quiet _ _)

theorem compare_cost (a b n : Nat) : (compareAt a b n).cost=stride n := by
  rw [compareAt,Device.cost_seq,cost];rfl

theorem compare_action (a b n : Nat) (w : Bool) :
    (compareAt a b n).action (level w true)=level (w || equal a b n) true := by
  rw [compareAt,Device.apply_seq,effect,Bool.true_and,finish,gate,if_pos rfl,Bool.and_true]

variable {x y : Row} {w : Bool} {s : State} {a b n i : Nat}

theorem read_bits (h : (word a b n).Live x y s) (l : i<n) :
    run x (130*i+26) (-60*i-13)=a.testBit i ∧
    run x (130*i+78) (-60*i-37)=b.testBit i := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    rw [word] at h
    by_cases e : i=n
    · subst n
      have r := wires h.split.2
      have f : frame x (10*i)=fun j => run x (130*i) (j-60*(i:Int)) := by
        funext j
        rw [frame];congr 1 <;> omega
      simp only [cost,f,Recurrent.translate,←run_add] at r
      rw [show (-13:Int)-60*i= -60*i-13 by omega,show (-37:Int)-60*i= -60*i-37 by omega] at r
      exact r
    exact ih h.split.1 (by omega)

theorem hit (h : (compareAt a b n).Live x y (level w true)) {t : Nat}
    (l : t<13*stride n) :
    pulse x t ↔ t=130*n ∧ w=false ∧ equal a b n=true := by
  by_cases e : t<130*n
  · exact iff_of_false (quiet _ _ _ h.split.1 _ (by rw [cost];omega))
      (fun h => Nat.ne_of_lt e h.1)
  have p := h.split.2
  rw [cost,effect,Bool.true_and] at p
  unfold stride at l
  rw [show t=13*(10*n)+(t-130*n) by omega,pulse,Marker.Kind.first.advance,
    Marker.Kind.first.exact p (by omega),show 13*(10*n)+(t-130*n)=t by omega]
  have r (u v : Bool) : level u v=Marker.Kind.first.wanted ↔ u=false ∧ v=true := by
    cases u <;> cases v <;> decide +kernel
  rw [r,show t-130*n=0 ↔ t=130*n by omega]
  simp [Marker.Kind.command]

end Rule30.Two.Renewal.Compare
