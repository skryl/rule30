import Rule30.CompassQueueFlareSwitchRead
import Rule30.CompassQueueFlareKeyPrepare

/-! End-to-end statements for the same detector on all supported
inputs and the independent one-bit diagnostics. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Prefix (alarm)
open CTS (next)
open Pulse (Word)
open Relay (tape after copies)

theorem stencil (t n : Nat) (w : Word) :
    board (t+1) n w=Quick.Seven.Library.Steer.Back.repair
      (dataRow (t+1) n w) (t+1) (Key.tap n-1) (Key.stencil n false) :=
  Key.prepare ..

theorem shortOff (w : Word) (h : w=[] ∨ w=[false]) :
    ¬alarm.eventually (code.row w) ∧
      first (Copy.flip (run (code.row w) 98) 913) 1823 := by
  have l : w.length≤1 := by rcases h with rfl|rfl <;> decide
  have e : w≠[true] := by rcases h with rfl|rfl <;> decide
  have g := (immediate w l).1
  rw [Prefix.hears,(short w l).1]
  refine ⟨e,?_⟩
  have u : Key.Open (Copy.flip (run (code.row w) 98) 913) 68 false := by
    apply Key.preserved g
    intro i hi
    rw [Copy.flip,if_neg (by change i<913 at hi;omega)]
  have z := Key.posted u ((Key.atRest u).mp ((short w l).2.mpr e))
  rw [show 3+26*(68+2)=1823 by decide] at z
  exact z

theorem smallMark :
    ¬target.marked (start [true]) ∧
    target.marked (next (start [true])) ∧
    (small [true]).Mark 3 1 ((small [true]).row 49) ∧
    first (code.row [true]) 1921 ∧ ¬rings (Copy.flip (run (code.row [true]) 98) 913) := by
  exact ⟨fun h => (by have e : (0:Nat)=1 := congrArg Fin.val h.1;omega),
    ⟨rfl,rfl⟩,appended.2.1,hit,physical.2.2.2⟩

theorem unbounded (m : Nat) :
    let t := depth m
    let p := tape m true
    let q := tape m false
    let x := code.row p
    let y := code.row q
    p.length=q.length ∧ p.length=t+1 ∧
    (∀ b i,i≤m → WritesPair (atStep (tape m b) (3*i+2))) ∧
    (∀ u≤t, Active (atStep p u)) ∧
    target.marked (atStep p (t+1)) ∧ (atStep p (t+1)).tape=copies (m+1) ∧
    Key.Aligned (large m true) 3 3 ∧ (large m true).Mark 3 1 ((large m true).row 3) ∧
    (∀ b u, u≤t+6 → (Key.event (run (code.row (tape m b)) u) ↔ u=t+6)) ∧
    first x (425+209*t) ∧
    (∀ u, Active (atStep q u)) ∧
    (∀ i, WritesPair (state m (3*i+2)) ∧ ∃ n≥3*i+2, readyAt m (3*i+2) n) ∧
    ¬rings y ∧
    ¬rings (Copy.flip (run x (t+6)) (211+104*↑t)) ∧
    first (Copy.flip (run y (t+6)) (211+104*↑t)) (419+208*t) :=
  ⟨(Relay.length m true).trans (Relay.length m false).symm,Relay.length ..,
    writes m,active m true,(generated m).1,(generated m).2,
    (promoted m).1,(promoted m).2.1,fun b _ h => (prior m b _ h).2,sent m,
    endless m,fun i => ⟨forever m i,recurring m _⟩,quiet m,changed m⟩

theorem alias :
    code.row [false,true,false,true]=code.row (tape 0 false) ∧
    Halts next target.marked (start [false,true,false,true]) ∧
    ¬alarm.eventually (code.row [false,true,false,true]) := by
  have e : code.row [false,true,false,true]=code.row (tape 0 false) := rfl
  exact ⟨e,⟨1,rfl,rfl⟩,by rw [e,Prefix.hears];exact quiet 0⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
