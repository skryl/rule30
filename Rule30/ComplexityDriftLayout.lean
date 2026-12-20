import Rule30.ComplexityDriftMachine

/-!
Sufficient input separation under a time-dependent code. An unroller
may change every prepended field at each age, provided it factors over
the next unused stock and each plate exposes only the designated key.
In particular this does not prescribe a clock period for the unroller.
-/
namespace Rule30.Complexity.Sweep.Drift
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n δ : Nat} {f : Nat → Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store

namespace Sensor

variable {g : Sensor} {r : Schedule α n} {budget j : Nat}

/-- `unwind t` precomputes the past t occupied slots. Each `panel`
has one variable, stored as one or more literal copies in the raw row.
A predecessor of arbitrary contents can begin immediately before it. -/
structure Layout (g : Sensor) (r : Schedule α n) (budget : Nat) where
  unwind : Nat → Tape → Tape
  start : ∀s,unwind 0 s=s
  panel : Nat → Slot α n → Bool → Tape → Tape
  width : ∀t,t<budget → ∀a b, Prefix (panel t a b) (g.span r)
  peel : ∀t,t<budget → ∀a v s,
    unwind t (g.pack (Flow.load (input v) (r.issue t a) s))=
      panel t a (v a.key) (unwind (t+1) s)
  pin : Nat → Slot α n → Nat → Nat → Bool
  expose : ∀t,t<budget → ∀a j z {w : Tape → Tape}, Prefix w j →
    ∀b s, steps (w (panel t a b s)) 2 z=
      if pin t a j z then b else steps (w (panel t a false s)) 2 z

namespace Layout
variable (l : Layout g r budget) (v : α → Bool)

def port : Nat → List (Slot α n) → Nat → Nat → Option α
  | _,[],_,_ => none
  | t,a::p,k,z =>
    if l.pin t a k z then some a.key else port (t+1) p (k+g.span r) z

theorem every (p : List (Slot α n)) (t : Nat) (b : t+p.length≤budget)
    (s : Tape) (z : Nat) {w : Tape → Tape} (h : Prefix w j) :
    steps (w (l.unwind t (g.plan r v t p s))) 2 z=
      match l.port t p j z with
      | some key => v key
      | none => steps (w (l.unwind t (g.plan r (fun _=>false) t p s))) 2 z := by
  induction p generalizing t w j with
  | nil => simp only [plan,port]
  | cons a p ih =>
    rw [List.length_cons] at b
    have m : t<budget := by omega
    rw [plan,plan,l.peel t m,l.peel t m,l.expose t m a _ z h,port]
    cases e : l.pin t a j z with
    | true => simp only [if_true]
    | false =>
      simp only [Bool.false_eq_true,if_false]
      exact ih (t+1) (by omega) (h.thenDo (l.width t m a false))

theorem unsigned (l : Layout g r budget) (w : List (Layer α n)) (b : w.length*n≤budget) (z : Int) :
    (∃c : Bool,∀v : α → Bool,g.window r v (order w) z=c) ∨
      (∃k : α,∀v : α → Bool,g.window r v (order w) z=v k) := by
  have bound : 0+(order w).length≤budget := by simpa [size]
  by_cases e : g.site r (order w)-↑(g.time r (order w))≤z ∧
      z≤g.site r (order w)+↑(g.time r (order w))
  · by_cases p : 0<z
    · exact .inl ⟨false,fun v=> by rw [window,if_pos e];exact RingScan.blank _ _ p⟩
    let zero : α → Bool := fun _=>false
    have y (v : α → Bool) : g.window r v (order w) z=
        match l.port 0 (order w) 16 (-z).toNat with
        | some key => v key
        | none => steps (g.board r zero (order w)) 2 (-z).toNat := by
      rw [window,if_pos e,seed,RingScan.row,if_neg p]
      have a := l.every v (order w) 0 bound (prefixTape [false] Field.empty)
        (-z).toNat (w:=Machine.Fixed.supply 0 false) (fixed (Field.head false).testBit 16)
      rw [l.start,l.start] at a
      exact a
    cases c : l.port 0 (order w) 16 (-z).toNat with
    | none => exact .inl ⟨_,fun v => by rw [y,c]⟩
    | some k => exact .inr ⟨k,fun v=> by rw [y,c]⟩
  exact .inl ⟨false,fun v=>if_neg e⟩

end Layout
end Sensor

end Rule30.Complexity.Sweep.Drift
