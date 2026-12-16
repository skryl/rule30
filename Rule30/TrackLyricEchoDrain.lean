import Rule30.TrackLyricEcho
import Rule30.PentaTollEastStrikeGridFifoBridge

/-! Read a single bit on the unedited FIFO orbit. The path uses
time alone. With arbitrary eastern extent the statement concerns
arbitrarily late hits. A uniform extent bound gives safety from tick 0. -/
namespace Rule30.TrackLyric.EchoDrain
open Penta.Toll.East.StrikeGrid.Fifo
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1000

def high (q : Fin 1 → Nat → Bool) := q 0 0=true

def pin (warm t : Nat) := Echo.path (-8) warm 524288 69556 t

theorem dark (u : Word) : ∀j,7+(u.length:Int)<j → Drain.install.row u j=false := by
  intro j l
  rw [Drain.east _ j (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem bit (x : Row) (t : Nat) (i : Int) :
    high (Echo.window x t i 1) ↔ run x t i=true := by
  simp [high,Echo.window]

theorem stored (u : Word) :
    Echo.sampled high (Drain.install.row u) (-8) 524288 69556 ↔
      ∃k,queue (Drain.install.row u) k=[] := by
  simp only [Echo.sampled,bit]
  constructor
  · rintro ⟨v,l,h⟩
    exact ⟨v/524288,(Drain.pin _ _).mp (by rwa [show 524288*(v/524288)+69556=v by omega])⟩
  rintro ⟨k,h⟩
  exact ⟨_,show (524288*k+69556)%524288=69556 by omega,(Drain.pin _ _).mpr h⟩

theorem oneCell (u : Word) (warm : Nat) :
    (∀cut : Nat,∃t,cut≤t ∧ run (Drain.install.row u) t (pin warm t)=true) ↔
      ∃k,queue (Drain.install.row u) k=[] := by
  have e := Echo.recurring high (by simp [high]) (dark u) (-8) warm 524288 69556
  simp only [Echo.reports,bit] at e
  exact e.trans (stored u)

theorem safe (u : Word) {warm : Nat} (l : 4*u.length+58≤warm) :
    (∃t,run (Drain.install.row u) t (pin warm t)=true) ↔
      ∃k,queue (Drain.install.row u) k=[] := by
  have q : Echo.threshold (7+u.length) (-8) 1≤warm := by unfold Echo.threshold;omega
  have e := Echo.once high (by simp [high]) (dark u) q 524288 69556
  simp only [Echo.reports,bit] at e
  exact e.trans (stored u)

theorem every (u : Word) (warm k : Nat) (q : queue (Drain.install.row u) k=[])
    (n : Nat) (e : 4*u.length+58≤n) (f : warm≤n) (g : 524288*k+69556≤n) :
    let t := 2^n+(524288*k+69556)
    run (Drain.install.row u) t (pin warm t)=true := by
  have h := Echo.repeats high (dark u) (-8) warm 524288 69556 (524288*k+69556)
    (by omega) ((bit ..).mpr ((Drain.pin _ _).mpr q)) n (by unfold Echo.threshold;omega) f g
  rw [Echo.reports,bit] at h
  exact h

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Bridge.Delivery Track.Latch.Fixed.program (Sender.input p s)
      ((Bridge.install aux).row (Sender.input p s))) (warm : Nat) :
    let x := (Bridge.install aux).row (Sender.input p s)
    (∀cut : Nat,∃t,cut≤t ∧ run x t (pin warm t)=true) ↔ Two.CM.Terminates p s := by
  have e := Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have r := (Two.CM.correct p s).trans (Two.CM.partialRun p s)
  rw [Bridge.install,Release.mountRow] at h ⊢
  exact (oneCell _ warm).trans ((Bridge.empty e h).trans r)

end Rule30.TrackLyric.EchoDrain
