import Rule30.GridRevisitPhaseForkWakeShieldCompare

/-!
Causality of the tie breaker. Alter a single ordinary cell two ticks
before the transfer completes. It now controls the comparison whenever
the two operands tie. No other cell or incoming operand is replaced.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield.Compute
open Subtract.Delay.Hold
open Subtract.Delay.Hold.Epoch
open LampStop.Borrow.Toggle
open Write (Op)
open HiddenTile.Restart (Past)
open HiddenFollow.Pair (Bits)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d : Bool} {v : List Op}

open Write.Arithmetic (check)
open HiddenTile.Relay (put)
open HiddenTile (Strip)
open Ruler (frame)
open LampStop.Octave.Half.Band (Idle)

def pin (t : Nat) := Dense.mark (time t)+15
def changed (x : Row) (t : Nat) (b : Bool) := put (run x (pin t)) (-10) (!b)

theorem contact (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (v : List Op) :
    Fits (run (run (load x j p t d v) (pin t)) 2)
      (face (pulse true (decide (0<k) ^^ d) 1) (Write.Finite.west v)) := by
  rw [←run_add,show pin t+2=arrive t by unfold pin arrive;omega]
  exact enter h _ _

theorem generated (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (v : List Op) :
    run (load x j p t d v) (pin t) (-10)=(!Station.bit k d) := by
  rw [Station.bit,Bool.not_not]
  apply Contact.bit
  intro i l
  rw [contact h d v _ (by omega)]
  exact face_sites _ _ _ l

theorem steer (h : Fetch.Signal x j p (t+34*(8*k)) c) (d b : Bool) (v : List Op) :
    Fits (run (changed (load x j p t d v) t b) 146) (Write.Finite.install v b) := by
  have w := Write.Finite.enter (Contact.replace (contact h d v) (!b))
  rwa [←run_add,Bool.not_not] at w

set_option maxHeartbeats 5000000 in
theorem early : ∀d b c,∀r : Fin 2,
    ¬∀i : Fin 24,15+r.val≤4+i.val →
      (Switch.layer d b c (15+r.val)).testBit (4+i.val-(15+r.val))=Probe.marker.testBit i.val := by
  decide +kernel

theorem preserved (x : Row) (b : Bool) (l : s<2) {i : Int} (q : i< -11) :
    run (put x (-10) b) s i=run x s i := by
  rcases show s=0 ∨ s=1 by omega with rfl|rfl
  · rw [run,put,if_neg (by omega),run]
  rw [run,run,Rule30.step,put,put,put,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),run,run,Rule30.step]

theorem clean (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d b : Bool) (v : List Op) (l : s<146) :
    ¬Probe.detector.fires (run (changed (load x j p t d v) t b) s) := by
  by_cases m : s<2
  · intro bad
    let z := load x j p t d v
    have g : Idle (Switch.drive (decide (0<k)) c) (run z (Dense.mark (time t))) (-4) 17 :=
      Switch.pressure (transmitted h (count t))
    have q : ∀i,i< -4 → run z (Dense.mark (time t)) i=Switch.initial d (Write.Finite.west v) i :=
      Switch.prepared (transmitted h (count t))
    apply early d (decide (0<k)) c ⟨s,m⟩
    intro i f
    dsimp only at f ⊢
    have a := (Probe.fires _).mp bad ⟨i.val,by omega⟩
    dsimp only at a
    rw [changed,preserved _ _ m (by omega),←run_add,pin,Nat.add_assoc,run_add] at a
    have w := Switch.fly q g (15+s) (by omega) (4+i.val-(15+s)) (by omega)
    rw [frame,show (-40+↑(4+i.val-(15+s):Nat)+↑(15+s:Nat):Int)= -36+↑i.val by omega] at w
    exact w.symm.trans a
  rw [show s=2+(s-2) by omega,run_add]
  exact Write.Finite.quiet (Contact.replace (contact h d v) (!b)) _ (by omega)

theorem forced (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d b : Bool) {a f w : Nat} (l : a<2^w) (u : f<2^w) (s : Nat) :
    let z := load x j p t d (check true w a f)
    Probe.detector.fires (run (changed z t b) s) ↔
      s+pin t=report t w ∧ (a<f ∨ (a=f ∧ b=true)) := by
  dsimp only
  by_cases v : s<146
  · exact iff_of_false (clean h d b _ v) (by unfold report sample arrive pin;omega)
  have z := Write.Arithmetic.exact_time (steer h d b _) l u (s-146) (sub:=true)
  rw [←run_add,Nat.add_sub_of_le (by omega : 146≤s),Write.Arithmetic.flag,if_pos rfl,tie] at z
  rw [z]
  exact and_congr (by unfold report sample arrive pin;omega) Iff.rfl

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield.Compute
