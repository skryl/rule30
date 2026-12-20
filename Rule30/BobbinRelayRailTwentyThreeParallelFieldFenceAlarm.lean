import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceBreak

/-!
A local comparison works without knowing either the time of the
first debit or the phase within a command. The detector occupies
the straight line 27x+13t = -638 rounded west, with a fixed lag
of twelve ticks and twelve sites. It may run at every tick.
All points further west also stay silent in a legal execution.
This is a moving detector. No stationary halt test is inferred.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def line (t : Nat) : Int := (-638-13*↑t)/27

def Bad (y : Row) (t : Nat) (j : Int) : Prop :=
  run y (t+12) j ≠ run y t (j-12)

def rings (y : Row) : Prop := ∃t, Bad y t (line (t+12))

theorem physical (x : Tape) (t r : Nat) :
    Bad (row x) t (↑(t+12:Nat)-↑r) ↔ ¬Echo x t r := by
  rw [Echo,←run_eq,←run_eq]
  simp only [atTime,Cascade.frame,Int.zero_add,Bad,
    show ↑(t+12:Nat)-(↑r:Int)-12=↑t-↑r by omega]

variable (a b : Bits) (f : Meter.Program) (c : Bool)

theorem underflow (j : Nat) (e : Meter.Safe a b f c j)
    (u : ¬Legal (Meter.value a b f c j) (f j) (out c a b j)) :
    let y := row (Meter.tape a b f c)
    Bad y (540*j+508) (-274-260*↑j) ∨ Bad y (540*j+535) (-287-260*↑j) := by
  rcases firstFail a b f c j e u with h|h
  · left
    rw [show -274-260*↑j=(↑(540*j+508+12:Nat):Int)-↑(16+800*j+778:Nat) by omega,physical]
    exact h
  right
  rw [show -287-260*↑j=(↑(540*j+535+12:Nat):Int)-↑(16+800*j+818:Nat) by omega,physical]
  exact h

theorem witness (j : Nat) (e : Meter.Safe a b f c j)
    (u : ¬Legal (Meter.value a b f c j) (f j) (out c a b j)) :
    rings (row (Meter.tape a b f c)) := by
  rcases underflow a b f c j e u with h|h
  · refine ⟨540*j+508,?_⟩
    rw [show line (540*j+508+12)= -274-260*↑j by unfold line;omega]
    exact h
  refine ⟨540*j+535,?_⟩
  rw [show line (540*j+535+12)= -287-260*↑j by unfold line;omega]
  exact h

theorem clear (p : ∀j,Meter.Safe a b f c j) (t : Nat) (z : Int) (h : z≤line (t+12)) :
    ¬Bad (row (Meter.tape a b f c)) t z := by
  unfold line at h
  let r := (↑(t+12:Nat)-z).toNat
  let j := (r-16)/800
  let k := (r-16)%800
  have e : r=16+800*j+k := by unfold j k r;omega
  have g := block a b f c j (p _) t k (by unfold k;omega) (by unfold r at *;omega)
  rw [show z=↑(t+12:Nat)-↑(16+800*j+k:Nat) by unfold r at *;omega,physical]
  exact fun e => e g

theorem silent :
    ¬rings (row (Meter.tape a b f c)) ↔ ∀j,Meter.Safe a b f c j := by
  constructor
  · intro h j
    induction j with
    | zero => simp [Meter.Safe]
    | succ j ih =>
      intro i l
      by_cases z : i=j
      · subst i
        exact Classical.byContradiction (fun u => h (witness a b f c j ih u))
      exact ih i (by omega)
  rintro h ⟨t,e⟩
  exact clear a b f c h t _ (Int.le_refl _) e

theorem signal :
    rings (row (Meter.tape a b f c)) ↔
    ∃j,Meter.Safe a b f c j ∧ ¬Legal (Meter.value a b f c j) (f j) (out c a b j) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro u
    apply (silent a b f c).mpr _ h
    intro j
    induction j with
    | zero => simp [Meter.Safe]
    | succ j ih =>
      intro i l
      by_cases z : i=j
      · subst i
        exact Classical.byContradiction (fun d => u ⟨j,ih,d⟩)
      exact ih i (by omega)
  rintro ⟨j,e,u⟩
  exact witness a b f c j e u

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
