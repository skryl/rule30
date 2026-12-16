import Rule30.DoubleRelayBobbinTrackSoloFencePairShort
import Rule30.DoubleRelayBobbinTrackSoloFenceSparse

/-! A one-column notification from the last five cells of a light-speed wire.
The guard conditions forbid the one ambiguous early match. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Pair (arrival steps fire tune)
variable {x : Row} {s : Job} {p : Stage s}

def bell (x : Row) (t : Nat) :=
  run x (t+1) 11=true ∧
    (run x (t+2) 11=true ∨ run x t 11=false) ∧
    run x (t+3) 11=false ∧ run x (t+4) 11=false

def yes (x : Row) (t : Nat) := bell x t ∧ run x (t+5) 11=false

/-- At relative dates −5 through −2 the guard moves one site west
each tick. If the site-11 sample at −5 is high, so is the one at −3. -/
private theorem table : ∀ a b c d e f : Bool,
    localRule c d false=false →
    localRule (localRule a b c) (localRule b c d) false=false →
    localRule f (localRule e (localRule a b c) (localRule b c d)) false=false →
    e=true → f=true ∨ a=false := by decide +kernel

theorem wedge (t : Nat)
    (a : run x t 15=false) (b : run x (t+1) 14=false)
    (c : run x (t+2) 13=false) (d : run x (t+3) 12=false)
    (e : run x (t+1) 11=true) :
    run x (t+2) 11=true ∨ run x t 11=false := by
  have f : localRule (run x t 13) (run x t 14) false=false := by
    rw [←a]
    exact b.trans a.symm
  have g : localRule (run x (t+1) 12) (run x (t+1) 13) false=false := by
    rw [←b]
    exact c.trans b.symm
  have h : localRule (run x (t+2) 11) (run x (t+2) 12) false=false := by
    rw [←c]
    exact d.trans c.symm
  exact table (run x t 11) (run x t 12) (run x t 13) (run x t 14)
    (run x (t+1) 11) (run x (t+2) 11) f g h e

theorem suffix (h : Wire.Open (run x (fire p)) (11+↑(steps p)) (steps p))
    {t : Nat} (l : t+5=arrival p) (e : run x (t+1) 11=true) : bell x t ↔
    run x (t+3) 11=false := by
  have g := Pair.spacious p
  unfold arrival at l
  have guard (k : Nat) (a : k≤4) : run x (t+k) (15-↑k)=false := by
    have r := h (steps p-5+k) (by omega)
    rwa [←run_add,show fire p+(steps p-5+k)=t+k by omega,
      show (11:Int)+↑(steps p)-↑(steps p-5+k:Nat)-1=15-↑k by omega] at r
  exact ⟨fun h => h.2.2.1,fun f => ⟨e,wedge t (guard 0 (by decide))
    (guard 1 (by decide)) (guard 2 (by decide)) (guard 3 (by decide)) e,
    f,guard 4 (by decide)⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
