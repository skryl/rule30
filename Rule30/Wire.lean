import Rule30.Plan.Probe

/-!
A three-symbol shift inside Rule 30. A symbol is a bit or a blank.
An arbitrary concatenation moves right by twelve sites every twelve
ticks. At a fixed location an exact pattern recognizes each symbol,
with no reports between successive clock ticks.
-/
namespace Rule30.Wire
open Plan Planes

abbrev Symbol := Option Bool

private theorem symbols {P : Symbol → Prop} :
    (P none ∧ P (some false) ∧ P (some true)) ↔ ∀ a, P a := by
  constructor
  · rintro ⟨e, f, t⟩ (_ | (_ | _))
    · exact e
    · exact f
    · exact t
  · exact fun h => ⟨h _, h _, h _⟩

local instance (P : Symbol → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  decidable_of_iff _ symbols

private def bits (s : String) := s.toList.map (· == '1')

def short := bits "00001000111000"
def long := short ++ bits "111111"

/-- The three placements of one long word and two short words. -/
def code : Symbol → List Bool
  | some false => short ++ short ++ long
  | some true => short ++ long ++ short
  | none => long ++ short ++ short

def pattern : Symbol → List Bool
  | some false => bits "000000100"
  | some true => bits "001111110"
  | none => bits "001110000"

@[simp] theorem size (a : Symbol) : (code a).length = 48 := by decide +revert
@[simp] theorem width (a : Symbol) : (pattern a).length = 9 := by decide +revert

def detector (a : Symbol) : Detector :=
  ⟨26, pattern a, fun h => by have := width a; rw [h] at this; contradiction⟩

/-- Symbol indices increase to the left. Symbol zero starts at site 0. -/
def Carries (x : Row) (w : Int → Symbol) :=
  ∀ i : Int, slice x (-48*i) 48 = code (w i)

def evolve (u : List Bool) : Nat → List Bool
  | 0 => u
  | t+1 => evolve (Probe.shrink u) t

theorem evolve_slice (x : Row) (i : Int) (n t : Nat) :
    evolve (slice x i (n + 2*t)) t = slice (run x t) (i+t) n := by
  induction t generalizing x i with
  | zero => simp [run, evolve]
  | succ t ih =>
    rw [show n + 2*(t+1) = n + 2*t + 2 by omega, evolve, Probe.shrink_slice, ih,
      show t+1 = 1+t by omega, run_add, show i+1+t = i+↑(1+t) by omega]
    rfl

private theorem move (a b : Symbol) :
    (evolve (code a ++ code b) 12).take 48 = code a := by decide +revert +kernel

set_option maxHeartbeats 5000000 in
private theorem sense (a b v : Symbol) (k : Fin 4) (r : Fin 12) :
    (((evolve (code a ++ code b) r.val).drop (74-12*k.val-r.val)).take 9 = pattern v) ↔
       k.val = 0 ∧ r.val = 0 ∧ b = v := by
  decide +revert +kernel

theorem slice_add (x : Row) (i : Int) (a b : Nat) :
    slice x i (a+b) = slice x i a ++ slice x (i+a) b := by
  induction a generalizing i with
  | zero => simp [slice]
  | succ a ih =>
    rw [Nat.succ_add, slice, slice, ih, List.cons_append, show i+1+a = i+↑(a+1) by omega]

theorem slice_take (x : Row) (i : Int) {a b : Nat} (h : a ≤ b) :
    (slice x i b).take a = slice x i a := by
  apply List.ext_getElem
  · simp; omega
  intro k hk hk'
  rw [List.getElem_take, get_slice, get_slice]

/-- Equal input and translated output intervals give equality at each
site they contain. -/
theorem point {x y : Row} {a b : Int} {n : Nat} (h : slice x a n = slice y b n)
    (k : Nat) (hk : k < n) : x (a+k) = y (b+k) := by
  have eq := congrArg (fun u => u[k]?) h
  have hl : k < (slice x a n).length := by simpa
  have hr : k < (slice y b n).length := by simpa
  simpa only [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr,
    Option.some.injEq, get_slice] using eq

variable {x : Row} {w : Int → Symbol}

theorem Carries.pair (h : Carries x w) (i : Int) :
    slice x (-48*i) 96 = code (w i) ++ code (w (i-1)) := by
  rw [show 96 = 48+48 by rfl, slice_add, show -48*i+↑(48:Nat) = -48*(i-1) by omega, h i, h (i-1)]

/-- The 24 extra input cells needed to evolve one block are all inside
the block on its right. No assumption on the rest of the message. -/
theorem Carries.shift (h : Carries x w) (i : Int) : run x 12 (i+12) = x i := by
  let a := -(i/48)
  let k := (i%48).toNat
  have bound : k < 48 := by unfold k; omega
  have eq := move (w a) (w (a-1))
  rw [← h.pair a, show 96 = 72 + 2*12 by rfl, evolve_slice, slice_take _ _ (by decide), ← h a] at eq
  have site := point eq k bound
  rwa [show -48*a+↑(12:Nat)+k = i+12 by unfold a k; omega,
    show -48*a+k = i by unfold a k; omega] at site

theorem travel (shift : ∀ i, run x 12 (i+12) = x i) (n t : Nat) (j : Int) :
    run x (12*n+t) j = run x t (j-12*n) := by
  have once (m : Nat) (i : Int) : run x (12+m) i = run x m (i-12) := by
    induction m generalizing i with
    | zero => simpa [run] using shift (i-12)
    | succ m ih =>
      rw [← Nat.add_assoc, run, run, step, step, ih, ih, ih]
      congr 2 <;> omega
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [show 12*(n+1)+t = 12+(12*n+t) by omega, once, ih]
    congr 1
    omega

theorem Carries.travel_slice (h : Carries x w) (n t : Nat) (j : Int) (len : Nat) :
    slice (run x (12*n+t)) j len = slice (run x t) (j-12*n) len := by
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [get_slice, get_slice, travel h.shift]
  congr 1
  omega

/-- At the next symbol time the entire tape has advanced, including the
history to the right and every unread symbol to the left. -/
theorem Carries.clock (h : Carries x w) (n : Nat) :
    Carries (run x (48*n)) (fun i => w (i+n)) := by
  intro i
  rw [show 48*n = 12*(4*n)+0 by omega, h.travel_slice, run,
    show -48*i-12*↑(4*n) = -48*(i+n) by omega]
  exact h _

theorem Carries.detect (h : Carries x w) (v : Symbol) (t : Nat) :
    (detector v).fires (run x t) ↔ t%48 = 0 ∧ w (t/48 : Nat) = v := by
  let n := t/48
  let k : Fin 4 := ⟨(t%48)/12, by omega⟩
  let r : Fin 12 := ⟨t%12, by omega⟩
  have eq : t = 12*(4*n+k.val)+r.val := by unfold n k r; simp; omega
  have a := sense (w (n+1)) (w n) v k r
  have blocks := h.pair (↑n+1)
  rw [Int.add_sub_cancel] at blocks
  rw [← blocks] at a
  rw [show 96 = (96-2*r.val)+2*r.val by omega, evolve_slice, slice_drop,
      slice_take _ _ (by omega)] at a
  rw [← Probe.at_zero]
  change slice (run x t) 26 (pattern v).length = pattern v ↔ _
  rw [width, eq, h.travel_slice]
  rw [show -48*(↑n+1)+↑r.val+↑(74-12*k.val-r.val) = (26:Int) - 12*↑(4*n+k.val) by omega] at a
  rw [a]
  have phase : k.val = 0 ∧ r.val = 0 ↔ (12*(4*n+k.val)+r.val)%48 = 0 := by omega
  rw [← and_assoc, phase, show (12*(4*n+k.val)+r.val)/48 = n by omega]

end Rule30.Wire
