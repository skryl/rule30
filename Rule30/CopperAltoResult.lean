import Rule30.CopperAltoJoin

/-! A single ordinary run carries a live compiled interpreter, the preloaded high-only schedule, and a stationary meter for exact recurring cycles. Changing only the west supply can silence the same interpreted computation. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

open HiddenTile.Ivy.Fifo (config)
open Track.Latch.Bell (Lead)

def report (x : Row) (n : Nat) := Solo.rings (observation x) n=true

structure Checks (P v : Word) (H : Prop) : Prop where
  detector : (∃n,report (sheet P v) n) ↔ H
  exact : ∀n,report (sheet P v) n ↔ ∃k,Slot P v true (40*k+20) ∧
    524288*n=524287+Solo.contact P v (40*(k+1))
  before : ∀n,report (sheet P v) n → ∃k,Slot P v false (40*k) ∧
    524288*n=524287+Solo.contact P v (40*k) ∧ 524288*n+7<Solo.contact P v (40*k+1)
  every : H → ∃N,∀k,N≤k → ∃n,report (sheet P v) n ∧ 524288*n=524287+Solo.contact P v (40*k)

theorem monitor (t : Tuned P) (h : Emitter P v H) (a : Lead v) (u : Minuet.Regular P) :
    Checks P v H := by
  obtain ⟨e,g⟩ := Meter.stationary
  have s := Solo.monitor t h a u g
  have z : report (sheet P v)=Solo.reports (e.row []) P v := by
    funext n
    rw [report,sheet,same_meter (western _ _ _) g]
    rfl
  constructor <;> rw [z]
  · exact s.detector
  · exact s.exact
  · exact s.before
  · exact s.every

/-- The script seed includes an infinite western supply determined by all high times. -/
theorem script {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    Checks Track.Latch.Script.P (Track.Latch.Script.word p s)
      (Halts (Two.step p) (Two.stopped p) s) :=
  monitor Track.Latch.Bell.tuned (Track.Latch.Script.correct p s)
    (Track.Latch.Bell.lead _ _ _) Minuet.valid

theorem live_word (h : Emitter P v H) (s : Supply) (i : Nat) :
    let p := table P
    let w := Weave.input v
    let c := carrier p w (Meter.latchWide P) s
    let y := Ruler.frame c.row (whenAt c p w i)
    (∀j v,c.clock.parse y j v=true ↔ j=3*i ∧ v=line p w i) ∧
    (∃d,0<d ∧ (∀n,c.clock.Move p.size (Queue.data p).length y n ↔ n=d) ∧
      whenAt c p w (i+1)=whenAt c p w i+c.period*d) ∧
    whenAt c p w i<direct c p w i ∧ direct c p w i≤Solo.contact P v i ∧
    (readout c p w i=true ↔ High (initial P v) i) := by
  let p := table P
  let w := Weave.input v
  let c := carrier p w (Meter.latchWide P) s
  have a : line p w i≠[] := h.ongoing i
  have b := before (Meter.latchWide P) s a
  refine ⟨(source c p w i a).2,faithful c p w (loaded p w _ s) a,b.1,b.2,?_⟩
  exact (congrArg (·=true) ((raw c p w a).trans (Solo.actual p w a).symm) |>.to_iff).trans
    (Solo.true_bit h i)

def empty : Supply := ⟨fun _ => false,fun _ => 0,fun _ _ _ _ => rfl⟩

/-- Keeping the eastern program and tape unchanged while omitting the
western timing data gives the same interpreter states but no reports. -/
theorem silent (p : CTS.Program) (w : Word) (n : Nat) :
    ¬report (board p w empty.bits) n := by
  obtain ⟨e,g⟩ := Meter.stationary
  rw [report,same_meter (western _ _ _) g,Solo.rings,Solo.idle g (show empty.bits n=false from rfl)]
  simp

end Rule30.Copper.Alto
