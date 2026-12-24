import Rule30.Basic

/-! The west-moving four-cell control word. The exterior on its eastern
side plays no role in these statements about ordinary Rule 30 evolution. -/

namespace Rule30.WriteChain.Marker

abbrev Tape := Nat → Bool

/-- Site zero travels west at one cell per tick. -/
def slice (r : Row) (p : Int) (t : Nat) : Tape :=
  fun j => run r t (p-↑t-↑j)

def shift (w : Tape) : Tape := fun j => w (j+2) ^^ (w (j+1) || w j)

def evolve (w : Tape) : Nat → Tape
  | 0 => w
  | t+1 => shift (evolve w t)

theorem recur (r : Row) (p : Int) (t : Nat) :
    slice r p (t+1) = shift (slice r p t) := by
  funext j
  unfold slice shift
  rw [run,step,localRule]
  congr 2 <;> first | omega | (congr 1 <;> omega)

theorem physical (r : Row) (p : Int) (t : Nat) :
    slice r p t = evolve (slice r p 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [recur,ih,evolve]

theorem plus (w : Tape) (s t : Nat) :
    evolve w (s+t) = evolve (evolve w s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg shift ih

/-- An arbitrary exterior with a finite initial word at p, p-1, ... . -/
def install (outer : Row) (p : Int) (width n : Nat) : Row := fun z =>
  if z ≤ p ∧ p-z < ↑width then n.testBit (p-z).toNat else outer z

theorem outside (outer : Row) (p : Int) (width n : Nat) (z : Int)
    (h : p < z ∨ z ≤ p-↑width) : install outer p width n z = outer z := by
  exact if_neg (by omega)

theorem loaded (outer : Row) (p : Int) (width n j : Nat) (h : j < width) :
    slice (install outer p width n) p 0 j = n.testBit j := by
  unfold slice
  rw [run,install,if_pos (by omega)]
  congr 1
  omega

def grow (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 =>
    let u := grow n t
    (u >>> 2) ^^^ ((u >>> 1) ||| u)

theorem packed (n t : Nat) :
    evolve n.testBit t = (grow n t).testBit := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    rw [evolve,ih,grow,shift]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm]

theorem cone {a b : Tape} {width : Nat} (same : ∀ j, j < width → a j = b j)
    (t j : Nat) (h : 2*t+j < width) : evolve a t j = evolve b t j := by
  induction t generalizing j with
  | zero => exact same j (by omega)
  | succ t ih =>
    rw [evolve,evolve,shift,shift,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

theorem replay (outer : Row) (p : Int) (width n t j : Nat) (h : 2*t+j < width) :
    slice (install outer p width n) p t j = (grow n t).testBit j := by
  rw [physical,←packed]
  exact cone (loaded outer p width n) t j h

def Marked (w : Tape) (c : Bool) : Prop :=
  w 0 = c ∧ w 1 = false ∧ w 2 = true ∧ w 3 = true

instance (w : Tape) (c : Bool) : Decidable (Marked w c) := by
  unfold Marked
  infer_instance

def corridor (c : Bool) : Tape
  | 0 => c
  | 1 => false
  | 2 => true
  | 3 => true
  | _ + 4 => false

theorem advances (c : Bool) : shift (corridor c) = corridor (!c) := by
  funext j
  match j with
  | 0 => cases c <;> rfl
  | 1 | 2 | 3 | _ + 4 => rfl

def pulse (c : Bool) : Nat → Bool
  | 0 => c
  | t+1 => !(pulse c t)

theorem forever {r : Row} {p : Int} {c : Bool} (h : slice r p 0 = corridor c)
    (t : Nat) : slice r p t = corridor (pulse c t) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [recur,ih,advances,pulse]

/-- Each pulse writes a previously common 1 through the intervening 0.
The source at t is the destination written at t-1 when t is positive. -/
theorem chain {r : Row} {p : Int} {c : Bool} (h : slice r p 0 = corridor c)
    (t : Nat) : Marked (slice r p t) (pulse c t) ∧
      slice r p (t+1) 0 = (slice r p t 2 ^^ slice r p t 0) := by
  rw [forever h t,forever h (t+1),pulse]
  cases pulse c t <;> exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

end Rule30.WriteChain.Marker
