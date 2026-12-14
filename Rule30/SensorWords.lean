import Rule30.SensorAlarm

/-!
An exact computation on natural numbers represents every subsequent
right half-row when that half initially contains only finitely many ones.
-/
namespace Rule30.Sensor
open Motion Center Center.Reverse
open FastReturn (Agree)

def prefixBits (a : Bool) : Nat := if a then
    0x15f25685b352f810ab06f33e024087d4a1840d9afa7c430cd0a826047c545a9e05ee7b231d5cd4e3678b2e866f0a5e
  else
    0x15f25685b352f810ab019a479adebaac65e1a5c562d099a2220aa66d8818c60f146412ce11af7bc7fcec273a6f0a5e

private def matchAt (a : Bool) (i : Nat) :=
  code (pattern a).testBit expose i == (prefixBits a).testBit (372-i)

private def verify (a : Bool) : Nat → Bool
  | 0 => true
  | n+1 => verify a n && matchAt a n

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem cert (a : Bool) : verify a 373=true := by cases a <;> rfl

private theorem known (a : Bool) (n : Nat) (p : verify a n=true) (i : Nat) (hi : i<n) :
    matchAt a i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at p
    by_cases eq : i=n
    · subst i; exact p.2
    exact ih p.1 (by omega)

private theorem check (a : Bool) (i : Fin 373) :
    code (pattern a).testBit expose i.val=(prefixBits a).testBit (372-i.val) :=
  eq_of_beq (known a 373 (cert a) i.val i.isLt)

theorem intro_bits (a : Bool) (i : Nat) (hi : i<373) :
    wire a (372-i)=(prefixBits a).testBit i := by
  have e : Agree (receiver (Fork.tape (move a (wire a)))) (pattern a).testBit 380 :=
    band a
  rw [←fixed]
  have c := check a ⟨372-i,by omega⟩
  simp only [show 372-(372-i)=i by omega] at c
  exact (e.code_of expose _ (by omega : 372-i<380+expose.length)).trans c

def Packed (x : Row) (j : Int) (s : Nat) := ∀ i : Nat, x (j+i)=s.testBit i

def tick (s : Nat) := s ^^^ ((s >>> 1) ||| (s >>> 2))

def play (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => tick (play s n)

def update (a : Bool) (s : Nat) := play ((prefixBits a) ||| (s <<< 373)) 373

def archive (a : Bool) (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => update a (archive a s n)

variable {x : Row} {a b : Bool} {j : Int} {s : Nat}

theorem Packed.next (p : Packed x j s) : Packed (step x) (j+1) (tick s) := by
  intro i
  rw [step,show j+1+i-1=j+i by omega,show j+1+i=j+↑(1+i:Nat) by omega,
    show j+↑(1+i:Nat)+1=j+↑(2+i:Nat) by omega,p,p,p,tick,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  rfl

theorem Packed.play (p : Packed x j s) (t : Nat) :
    Packed (run x t) (j+t) (Sensor.play s t) := by
  induction t with
  | zero => simpa [run,Sensor.play]
  | succ t ih =>
    rw [show j+↑(t+1:Nat)=j+t+1 by omega]
    exact ih.next

set_option exponentiation.threshold 400 in
theorem Ready.prepend (h : Ready x a b) (p : Packed x 1 s) :
    Packed x (-372) (prefixBits a ||| (s <<< 373)) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases lt : i<373
  · rw [decide_eq_false (by omega : ¬373≤i),Bool.false_and,Bool.or_false,
      show (-372:Int)+i=0-↑(372-i:Nat) by omega,h.left,intro_bits _ _ lt]
  have small : prefixBits a<2^373 := by cases a <;> decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,
    decide_eq_true (by omega : 373≤i),Bool.true_and,
    show (-372:Int)+i=1+↑(i-373:Nat) by omega,p]

theorem Ready.words (h : Ready x a b) (p : Packed x 1 s) (n : Nat) :
    Packed (epoch x n) 1 (archive a s n) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    obtain ⟨_,r⟩ := h.revisit n
    rw [epoch_next]
    exact (r.prepend ih).play 373

theorem Ready.evaluate (h : Ready x a b) (p : Packed x 1 s) (n : Nat) :
    reading x n=test (archive a s n%128) := by
  have q := h.words p n
  unfold reading event
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 128=2^7 by rfl,Nat.testBit_mod_two_pow]
  by_cases lt : i<7
  · rw [word_bit _ _ lt,decide_eq_true lt,Bool.true_and]
    exact q i
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

end Rule30.Sensor
