import Rule30.DoubleRelayBobbinTrackRetrySignal

/-! One sampling window spans two times, with a choice of two out of
three cells. Each missed window costs a period of the deeper tap. The
running count of skipped periods keeps all future samples in order. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

structure Plan where
  lost : Nat → Channel
  missed : Nat → Nat

def Plan.lag (s : Plan) : Nat → Nat
  | 0 => s.missed 0
  | n+1 => s.lag n+s.missed (n+1)

def rounds (r : Nat) : Channel → Nat
  | .head => 2*r
  | _ => r

theorem shifted (j r : Nat) (c : Channel) :
    date j c (rounds r c)=due j c+2^(j+3)*r := by
  cases c <;> simp only [date,index,rounds,Nat.pow_succ,Nat.mul_assoc]

def start (q : Queue.Panel) (j t r : Nat) := t+q.P*(2^j+2^(j+3)*r)
def finish (q : Queue.Panel) (j t r : Nat) := t+q.P*(2^j*3+2^(j+3)*r)

def tick (q : Queue.Panel) (j t r : Nat) (c : Channel) :=
  t+q.P*date j c (rounds r c)

def value (q : Queue.Panel) (x : Row) (j t r : Nat) (c : Channel) :=
  run x (tick q j t r c) (q.tap (index j c)+↑(tick q j t r c))

def read (q : Queue.Panel) (x : Row) (j t r : Nat) (lost : Channel) :=
  recover lost (reference q j) (value q x j t r)

theorem samples (q : Queue.Panel) (x : Row) (j t r : Nat) (lost : Channel) :
    read q x j t r lost=receive q j (Ruler.frame x t) lost (rounds r) := by
  unfold read receive
  congr 1
  funext c
  rw [readAt,Queue.Panel.after,←Ruler.add]
  rfl

theorem omitted (q : Queue.Panel) (x : Row) (j t r : Nat) (lost : Channel)
    (a : Channel → Bool) (h : ∀c,c≠lost → a c=value q x j t r c) :
    recover lost (reference q j) a=read q x j t r lost := disregards _ _ h

theorem bounds (q : Queue.Panel) (j t r : Nat) (c : Channel) :
    start q j t r≤tick q j t r c ∧ tick q j t r c≤finish q j t r := by
  rw [start,finish,tick,shifted]
  have a : 2^j≤due j c ∧ due j c≤2^j*3 := by cases c <;> simp only [due] <;> omega
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right a.1 _)) _,
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right a.2 _)) _⟩

theorem order (q : Queue.Panel) (j t r u v : Nat) (a : t≤u) (b : r≤v) :
    finish q j t r+q.P*(2^(j+3)*(v-r))<start q (j+3) u v := by
  have h : 2^j*3+2^(j+3)*r+2^(j+3)*(v-r)<2^(j+3)+2^(j+3+3)*v := by
    rw [Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le b]
    apply Nat.add_lt_add_of_lt_of_le
    · rw [Nat.pow_add,show (2:Nat)^3=8 by decide]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [finish,start,Nat.add_assoc,←Nat.mul_add]
  exact Nat.add_lt_add_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left h (q.e.positive q.i))

theorem header (q : Queue.Panel) (j t r : Nat) : q.P≤start q j t r := by
  have a := Nat.two_pow_pos j
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<2^j+2^(j+3)*r by omega))
    (Nat.le_add_left ..)

theorem deferred (q : Queue.Panel) (j t r : Nat) : r<start q j t r := by
  have a := Nat.two_pow_pos j
  have h := Nat.le_mul_of_pos_left r (Nat.two_pow_pos (j+3))
  exact Nat.lt_of_lt_of_le (show r<2^j+2^(j+3)*r by omega)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (q.e.positive q.i)) (Nat.le_add_left ..))

end Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
