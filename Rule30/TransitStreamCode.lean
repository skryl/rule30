import Rule30.TransitStreamSuffix

/-!
Four-tick execution with no padding between records. Prepending
one instruction chooses seven local sites. A shift register inverts
the rest so that the next untranslated stream is available verbatim.
The inverse has 256 states. All checks reduce in the kernel.
-/
namespace Rule30.Transit.Stream.Code
open Carrier (evolve)

abbrev Tape := Nat → Bool

def start (r : Pair) := 32+64*r.2.toNat+128*r.1.toNat

def block (z : Nat) (b : Bool) :=
  z ||| ((b ^^ (evolve z 4).testBit 0).toNat <<< 8)

def feed (z : Nat) (b : Bool) := block z b >>> 1

def walk (w : Tape) (z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => feed (walk w z i) (w i)

def window (r : Pair) (w : Tape) (i : Nat) := block (walk w (start r) i) (w i)

def prepend (r : Pair) (w : Tape) : Tape := fun i => (window r w (i+1)).testBit 0

private theorem table : ∀ z : Fin 256, ∀ b : Bool,
    feed z.val b < 256 ∧ (evolve (block z.val b) 4).testBit 0=b := by
  decide +kernel

theorem walk.small (w : Tape) {z : Nat} (h : z<256) (n : Nat) :
    walk w z n<256 := by
  induction n with
  | zero => exact h
  | succ n ih => exact (table ⟨_,ih⟩ _).1

theorem start.small (r : Pair) : start r<256 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem correct (r : Pair) (w : Tape) (n : Nat) :
    (evolve (window r w n) 4).testBit 0=w n :=
  (table ⟨_,walk.small w (start.small r) n⟩ (w n)).2

theorem low (z : Nat) (b : Bool) {i : Nat} (lt : i<8) :
    (block z b).testBit i=z.testBit i := by
  simp [block,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬8≤i by omega]

theorem slide (r : Pair) (w : Tape) (n : Nat) {i : Nat} (le : i≤8) :
    (window r w n).testBit i=(window r w (n+i)).testBit 0 := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [show n+(i+1)=n+1+i by omega,← ih _ (by omega)]
    rw [window,window,low (i:=i) _ _ (by omega),walk,feed,Nat.testBit_shiftRight,
      Nat.add_comm 1]

theorem first (r : Pair) (w : Tape) {i : Nat} (le : i<7) :
    prepend r w i=(start r).testBit (i+1) := by
  rw [prepend,show i+1=0+(i+1) by omega,← slide r w 0 (by omega),window,walk,low _ _ (by omega),Nat.zero_add]

theorem data (r : Pair) (w : Tape) :
    prepend r w 6=r.1 ∧ prepend r w 5=r.2 ∧ prepend r w 4=true ∧
    ∀ i, i<4 → prepend r w i=false := by
  have code : (start r).testBit 7=r.1 ∧ (start r).testBit 6=r.2 ∧
      (start r).testBit 5=true ∧ ∀ i : Fin 4, (start r).testBit (i.val+1)=false := by
    rcases r with ⟨a,b⟩
    cases a <;> cases b <;> decide
  rw [first _ _ (by decide),first _ _ (by decide),first _ _ (by decide)]
  exact ⟨code.1,code.2.1,code.2.2.1,
    fun i hi => (first _ _ (by omega)).trans (code.2.2.2 ⟨i,hi⟩)⟩

theorem zero (r : Pair) (w : Tape) : (window r w 0).testBit 0=false := by
  rw [window,walk,low _ _ (by decide)]
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

end Rule30.Transit.Stream.Code
