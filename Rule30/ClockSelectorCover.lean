import Rule30.ForwardLoomWeave

/-!
A verified cover of prefixes in the moving frame. Each record gives
a width and the known cells, low ray first. Each byte of the recipe
proposes one record for the next tick. The check tests every present
record under all four assignments of the next two unknown cells.
-/
namespace Rule30.ClockSelector
open HiddenTile (Strip tick)
open Ruler (frame)

abbrev Record := Nat × Nat
abbrev Cover := List Record

def Holds (C : Cover) (x : Row) (j : Int) :=
  ∃ z ∈ C, Strip x j z.1 z.2

def take (C : Cover) (code : Nat) : Record :=
  let z := C[code%4]?.getD (0,0)
  let len := z.1 - code/16
  let p := z.2 + 2^z.1*(code/4%4)
  (len, tick p % 2^len)

def predict (C : Cover) (codes : Nat) :=
  let choice := fun i =>
    let c := (codes >>> (i*8)) % 256
    if c = 0 then [] else [take C (c-1)]
  choice 0 ++ choice 1 ++ choice 2 ++ choice 3

def accepts (D : Cover) (len p : Nat) : Bool :=
  D.any fun z => decide (z.1 ≤ len ∧ tick p % 2^z.1 = z.2)

def follows (D : Cover) (len p : Nat) :=
  accepts D len (p % 2^len) && accepts D len (2^len + p % 2^len) &&
  accepts D len (2^(len+1) + p % 2^len) &&
  accepts D len (2^(len+1) + (2^len + p % 2^len))

variable {D : Cover} {x : Row} {j : Int} {t n p : Nat}

theorem accepts_step (ok : accepts D n p = true)
    (h : Strip (frame x t) j (n+2) p) : Holds D (frame x (t+1)) j := by
  obtain ⟨z,m,v⟩ := List.any_eq_true.mp ok
  rw [decide_eq_true_eq] at v
  exact ⟨z,m,h.next.trim (by omega) v.2⟩

theorem follows_step (ok : follows D n p = true)
    (h : Strip (frame x t) j n p) : Holds D (frame x (t+1)) j := by
  simp only [follows, Bool.and_eq_true] at ok
  have a : p%2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have b : 2^n + p%2^n < 2^(n+1) := by rw [Nat.pow_succ]; omega
  rcases h.branch with f|f
  · have small : p%2^n < 2^(n+1) := by omega
    have g := f.branch
    rw [Nat.mod_eq_of_lt small] at g
    exact g.elim (accepts_step ok.1.1.1) (accepts_step ok.1.2)
  · have g := f.branch
    rw [Nat.mod_eq_of_lt b] at g
    exact g.elim (accepts_step ok.1.1.2) (accepts_step ok.2)

/-- The effective pair is the low ray and the OR of its two rays. -/
def Quiet (x : Row) (j : Int) (bit : Bool) :=
  x j = bit ∧ (x j || x (j+1)) = true

def cold (bit : Bool) (z : Record) : Bool :=
  decide (2 ≤ z.1 ∧ z.2.testBit 0 = bit ∧ (z.2.testBit 0 || z.2.testBit 1) = true)

theorem cold_sound {bit : Bool} {z : Record}
    (ok : cold bit z = true) (h : Strip x j z.1 z.2) : Quiet x j bit := by
  rw [cold, decide_eq_true_eq] at ok
  have a := h 0 (by omega)
  have b := h 1 (by omega)
  simp only [Int.natCast_zero, Int.add_zero, Int.natCast_one] at a b
  rw [Quiet,a,b]
  exact ok.2

def Pulse (x : Row) (j : Int) := Strip x j 16 0xbd59 ∨ Strip x j 16 0x5559

def finish (bit : Bool) (z : Record) :=
  cold bit z && decide (bit = true → 16 ≤ z.1 ∧ (z.2%65536 = 0xbd59 ∨ z.2%65536 = 0x5559))

def signal (endBit : Bool) : Nat → Nat → Cover → Nat → Bool
  | 0, _, C, _ => C.all (finish endBit)
  | steps+1, tick, C, codes =>
    let D := predict C codes
    C.all (fun z => cold (decide (tick%2 = 1)) z && follows D z.1 z.2) &&
      signal endBit steps (tick+1) D (codes >>> 32)

theorem signal_sound {C : Cover} {endBit : Bool} {steps codes : Nat}
    (ok : signal endBit steps t C codes = true) (h : Holds C (frame x t) j) :
    (∀ i, t ≤ i → i < t+steps → Quiet (frame x i) j (decide (i%2=1))) ∧
      Quiet (frame x (t+steps)) j endBit ∧
      (endBit = true → Pulse (frame x (t+steps)) j) := by
  induction steps generalizing C t codes with
  | zero =>
    obtain ⟨z,m,p⟩ := h
    rw [signal] at ok
    have cert := List.all_eq_true.mp ok z m
    rw [finish,Bool.and_eq_true,decide_eq_true_eq] at cert
    refine ⟨fun i u v => by omega,cold_sound cert.1 p,?_⟩
    intro e
    obtain ⟨l,g⟩ := cert.2 e
    exact g.elim (fun b => .inl (p.trim l b)) (fun b => .inr (p.trim l b))
  | succ steps ih =>
    obtain ⟨z,m,p⟩ := h
    rw [signal, Bool.and_eq_true] at ok
    have hp := List.all_eq_true.mp ok.1 z m
    rw [Bool.and_eq_true] at hp
    have next := ih ok.2 (follows_step hp.2 p)
    refine ⟨?_, by rw [show t+(steps+1)=t+1+steps by omega]; exact next.2⟩
    intro i l u
    by_cases e : i=t
    · subst i
      exact cold_sound hp.1 p
    exact next.1 i (by omega) (by omega)

end Rule30.ClockSelector
