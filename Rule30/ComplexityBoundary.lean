import Rule30.ComplexityWindowBound

/-!
Can two clocks carry a live delay between them? We first handle an
arbitrary incoming clock and an arbitrary strip. A positive time lag
makes equality of the two boundary histories a deterministic recursion
in reverse chronological order. A long periodic suffix in forward time
can therefore force the entire earlier history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace Field.Lift.Border

def send (x : Tape) (a : Ray) : Nat → Ray
  | 0 => a
  | n+1 => move (send x a n) (x n)

def Same (a b : Ray) (l : Nat) := ∀i<l,a i=b i

/-- Through time s the downstream history matches the input d ticks earlier.
Both sequences are indexed backwards from the same physical tick. -/
def Lag (x : Tape) (a : Ray) (w d s : Nat) :=
  ∀i<s,send x a w i=a (i+d)

variable {a b : Ray} {w d s l p k : Nat} {x : Tape}

theorem causal (e : Same a b l) (x : Tape) (w : Nat) :
    Same (send x a w) (send x b w) l := by
  induction w with
  | zero => exact e
  | succ w ih =>
    intro i h
    rw [send,send]
    induction i with
    | zero => rw [move,move,ih _ h]
    | succ i rec => rw [move,move,ih _ h,rec (by omega)]

theorem forced (g : Lag x a w d s) (pos : 0<d)
    (e : Same a b d) (c : ∀i,send x b w i=b (i+d)) : Same a b (s+d) := by
  intro i h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases r : i<d
    · exact e i r
    have y : Same a b i := fun j v => ih j v (by omega)
    have u := (g (i-d) (by omega)).symm.trans
      ((causal y x w (i-d) (by omega)).trans (c _))
    rwa [Nat.sub_add_cancel (by omega)] at u

theorem transmit (g : Lag x a w d s) (h : l≤s) (e : Same a b (l+d)) :
    ∀i<l,send x b w i=b (i+d) := by
  intro i v
  rw [←causal e x w i (by omega),g i (by omega),e _ (by omega)]

theorem periodic (h : Cycle a p) (x : Tape) (w : Nat) :
    Cycle (send x a w) (p*2^w) := by
  induction w with
  | zero => simpa [send] using h
  | succ w ih => rw [send,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two];exact doubled ih _

theorem longer (h : Cycle b p) (w : Nat) : Cycle b (p*2^w) := by
  induction w with
  | zero => simpa using h
  | succ w ih =>
    intro t
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,←Nat.add_assoc,ih,ih]

theorem infinite (a b : Ray) (h : Cycle a p) (q : Cycle b p) (l : 0<p)
    (e : ∀i<p,a i=b (i+d)) : ∀i,a i=b (i+d) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases y : i<p
    · exact e i y
    have z := ih (i-p) (by omega)
    rw [←h (i-p),←q (i-p+d),Nat.sub_add_cancel (by omega),
        show i-p+d+p=i+d by omega] at z
    exact z

theorem general (g : Lag x a w d s) (pos : 0<d) (h : Cycle b p) (v : 0<p)
    (t : p*2^w≤s) (e : Same a b (p*2^w+d)) : Same a b (s+d) := by
  apply forced g pos (fun j v => e j (by omega))
  exact infinite _ _ (periodic h x w) (longer h w) (Nat.mul_pos v (Nat.two_pow_pos _))
    (transmit g t e)

end Field.Lift.Border
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
