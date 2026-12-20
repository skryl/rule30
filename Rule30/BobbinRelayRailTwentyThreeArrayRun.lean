import Rule30.BobbinRelayRailTwentyThreeArray

/-! An arbitrary row of independent memory words has the same clock
at every cut. No neighboring data bit enters another block's input
during the 23 ticks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

abbrev Pattern := Nat → Nat
abbrev Data := Nat → Bool

structure Layer (x : Row) (p : Int) (z : Nat) (f : Pattern) : Prop where
  east : ∀i : Nat, Block x (p+299*(↑i+1)) 299 z
  west : ∀i : Nat, Block x (p-372*↑i) 372 (f i)

def mounted (x : Row) (p : Int) (f : Data) := Layer x p base (fun i => tile (f i))

variable {x : Row} {p : Int} {z z' : Nat} {f g : Pattern} {k : Nat} {a : Data}

theorem Block.restrict {l w t : Nat} (h : Block x p l w) (e : w%2^l=t) :
    Block x p l t := by
  intro j r
  rw [h j r,←e,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and]

theorem Layer.shift (h : Layer x p z f) (t : Trace) (u : check 297 t z z'=true)
    (v : ∀ i, check 370 t (f i) (g i)=true) :
    Layer (Rule30.run x t.length) (p+↑t.length) z' g := by
  induction t generalizing x p z f with
  | nil =>
    rw [check,beq_iff_eq] at u
    rw [List.length_nil,Int.natCast_zero,Int.add_zero,Rule30.run]
    exact ⟨fun i => (h.east i).restrict u,
      fun i => (h.west i).restrict (by simpa only [check,beq_iff_eq] using v i)⟩
  | cons q t ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at u v
    have e (i : Nat) : level x (p+299*↑i)=q := by
      have r := h.east i
      rw [show p+299*(↑i+1)=p+299*↑i+↑(297+2:Nat) by omega] at r
      exact (Block.sends (l:=297) r).trans u.1
    have w (i : Nat) : level x (p-372*↑i)=q := by
      cases i with
      | zero => simpa using e 0
      | succ i =>
        have r := h.west i
        rw [show p-372*↑i=p-372*↑(i+1:Nat)+↑(370+2:Nat) by omega] at r
        exact (Block.sends (l:=370) r).trans (v i).1
    have y : Layer (Rule30.step x) (p+1) (Repeat.nextBits q z)
        (fun i => Repeat.nextBits q (f i)) := by
      constructor
      · intro i
        rw [show p+1+299*(↑i+1)=(p+299*(↑i+1))+1 by omega]
        exact (h.east i).tick (by simpa only [Int.natCast_add,Int.natCast_one] using e (i+1))
      · intro i
        rw [show p+1-372*↑i=p-372*↑i+1 by omega]
        exact (h.west i).tick (w i)
    rw [List.length_cons,show p+↑(t.length+1:Nat)=p+1+↑t.length by omega,
      Nat.add_comm,Rule30.run_add]
    exact ih y u.2 (fun i => (v i).2)

theorem pulse (h : mounted x p a) :
    mounted (Rule30.run x 23) (p+23) (fun i => !a i) :=
  Layer.shift h clock clocked (fun i => flips (a i))

theorem cycle (h : mounted x p a) (n : Nat) :
    mounted (Rule30.run x (23*n)) (p+↑(23*n:Nat)) (fun i => phase (a i) n) := by
  induction n generalizing x p a with
  | zero =>
    have e : (fun i => phase (a i) 0)=a := by funext i;cases a i <;> rfl
    simpa only [e,Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero] using h
  | succ n ih =>
    rw [show p+↑(23*(n+1):Nat)=p+23+↑(23*n:Nat) by omega,
      show 23*(n+1)=23+23*n by omega,Rule30.run_add]
    simp only [phase_succ]
    exact ih (pulse h)

theorem read (h : mounted x p a) (i n : Nat) :
    Rule30.run x (23*n) (p+↑(23*n:Nat)-372*↑i-5)=phase (a i) n := by
  have e := (cycle h n).west i 4 (by decide)
  rw [western,show p+↑(23*n:Nat)-372*↑i-1-↑(4:Nat)=p+↑(23*n:Nat)-372*↑i-5 by omega,pin] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
