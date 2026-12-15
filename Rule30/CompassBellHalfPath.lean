import Rule30.CompassBellHalfScan
import Rule30.CompassBellHalfRecord

/-!
From Bell records to the finite transducer. The gate value used
in the mark flag is the physical sample, which may be buffered for
one record. A lit cursor indicates a token. A dark one indicates
the first empty suffix, even when the tape emitted no tokens.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open Queue.Half (target Spot)
open Crest (Fetch Reads)

/-- Use the measured first-pass gate directly. -/
def listen (s : State) (b g : Bool) : State :=
  ⟨s.slot+1,(update s.mode (unitAt s.slot b)).1,s.flag || g⟩

inductive Hop (x : Row) : Nat → State → Spot → State → Prop
  | dark {t u s} : Fetch x t u none false → Hop x t s ⟨u,false⟩ s
  | lit {t u b g s} : Fetch x t u (some b) g → (next s b).2=true →
      Hop x t s ⟨u,true⟩ (listen s b g)
  | skip {t u b g s z k} : Fetch x t u (some b) g → (next s b).2=false →
      Hop x u (listen s b g) z k → Hop x t s z k

variable {x : Row} {s f k : State} {t u j n : Nat} {w : Bits} {z v : Spot}

theorem Hop.forward (h : Hop x t s z f) : t<z.time := by
  induction h with
  | dark a | lit a _ => exact a.forward
  | skip a _ _ ih => exact Nat.lt_trans a.forward ih

theorem Hop.unique (h : Hop x t s z f) (a : Hop x t s v k) : z=v ∧ f=k := by
  induction h with
  | dark g =>
    cases a with
    | dark r => obtain ⟨rfl,_⟩ := g.unique r;exact ⟨rfl,rfl⟩
    | lit r _ | skip r _ _ => exact nomatch (g.unique r).2.1
  | lit g b =>
    cases a with
    | dark r => exact nomatch (g.unique r).2.1
    | lit r _ =>
      obtain ⟨rfl,e,rfl⟩ := g.unique r
      cases Option.some.inj e
      exact ⟨rfl,rfl⟩
    | skip r c _ =>
      cases Option.some.inj (g.unique r).2.1
      simp [b] at c
  | skip g b _ ih =>
    cases a with
    | dark r => exact nomatch (g.unique r).2.1
    | lit r c =>
      cases Option.some.inj (g.unique r).2.1
      simp [b] at c
    | skip r _ p =>
      obtain ⟨rfl,e,rfl⟩ := g.unique r
      cases Option.some.inj e
      exact ih p

/-- A mathematical account of one full forward traversal. -/
structure Trail (x : Row) (t : Nat) (s : State) (n : Nat) (f : State) where
  point : Nat → Spot
  state : Nat → State
  begin : Hop x t s (point 0) (state 0)
  hop : ∀ i, i<n → Hop x (point i).time (state i) (point (i+1)) (state (i+1))
  light : ∀ i, i≤n → ((point i).lit=true ↔ i<n)
  final : state n=f

namespace Trail

def stop (a : Fetch x t u none false) (s : State) : Trail x t s 0 s where
  point _ := ⟨u,false⟩
  state _ := s
  begin := .dark a
  hop _ h := absurd h (Nat.not_lt_zero _)
  light _ _ := by simp
  final := rfl

def prepend (a : Hop x t s ⟨u,true⟩ k) (h : Trail x u k n f) :
    Trail x t s (n+1) f where
  point i := match i with | 0 => ⟨u,true⟩ | i+1 => h.point i
  state i := match i with | 0 => k | i+1 => h.state i
  begin := a
  hop i hi := by
    cases i with
    | zero => exact h.begin
    | succ i => exact h.hop i (by omega)
  light i hi := by
    cases i with
    | zero => simp
    | succ i => exact (h.light i (by omega)).trans (by omega)
  final := h.final

def silent {b g : Bool} (a : Fetch x t u (some b) g) (no : (next s b).2=false)
    (h : Trail x u (listen s b g) n f) : Trail x t s n f where
  point := h.point
  state := h.state
  begin := .skip a no h.begin
  hop := h.hop
  light := h.light
  final := h.final

end Trail

theorem board (a : Reads x target j t w) (s : State) (e : s.slot=phase target j) :
    Nonempty (Trail x t s (run s w).2 (run s w).1) := by
  induction a generalizing s with
  | endOf g => exact ⟨.stop g s⟩
  | @bit t u j b w g _ ih =>
    have eq : listen s b (armed target j && b)=(next s b).1 := by
      rw [listen,next]
      simp only [armed,←e]
      rfl
    have a : (next s b).1.slot=phase target (j+1) := by
      change s.slot+1=_
      rw [e]
      exact Fin.ext (rotation target j)
    obtain ⟨h⟩ := ih _ a
    simp only [run]
    cases v : (next s b).2 with
    | false =>
      rw [show Bool.toNat false=0 from rfl,Nat.zero_add]
      exact ⟨.silent g v (by rw [eq];exact h)⟩
    | true =>
      rw [show Bool.toNat true=1 from rfl,Nat.add_comm 1]
      exact ⟨.prepend (.lit g v) (by rw [eq];exact h)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
