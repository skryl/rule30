import Rule30.GridRevisitPhaseDelayRankRoute

/-!
At the early decision point both paths show exactly the same 16
leading bits. The seventeenth cell selects whether the word is an
actual marker. This test uses exactly the same time and site on the
two paths, including after a diagnostic write to the live input.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
open HiddenFollow HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenTile.Relay (put)
open Ruler (frame)
open TagRelay.Sixteen
open Packet (Has evolve)
open Scan (Mark)

def flag (d : Bool) : Nat := if d then 26882 else 92418
def delayed (d : Bool) : Nat := if d then 25137 else 95575

private def seed0 := seed .base true
private def preview := evolve seed0 480

set_option maxRecDepth 30000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem certificate :
    Ending.check 536 preview 480 (1194+State.base.width) seed0 0xffffffffffffffff
      (Tap.first .base)=true := by decide +kernel

private theorem bits : ∀i : Fin 17, preview.testBit (519+i.val)=(flag false).testBit i.val :=
  by decide +kernel

variable {x : Row} {i j : Int} {d : Bool}

private theorem slow (h : State.base.On x j) (p : Unary.Read x j State.base.phase) :
    Strip (frame x 480) (j-675) 17 (flag false) := by
  have f : Has (view x (j-1194)) 0 1194 (Phase.body true State.base.phase) := by
    intro k l
    rw [view,Int.zero_add]
    exact (p k l).symm
  have u : Has (view x (j-1194)) (0+↑(1194:Nat)) State.base.width State.base.code := by
    intro k l
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (h k l).symm
  have z := ((Ending.begin (f.append u)).advance certificate).1
  rw [Tap.plane] at z
  intro k l
  have g := z (519+k) (by omega)
  rw [view,show j-1194+(0+↑(519+k:Nat))=j-675+↑k by omega] at g
  exact g.symm.trans (bits ⟨k,l⟩)

theorem decidePath (h : Tap.Core x j d) (p : Tally.Section.sample.On x j 531) :
    Strip (frame x 871) (j-675) 17 (flag d) := by
  obtain ⟨a,b⟩ := h.exit
  have r := p.wait b
  cases d
  · have e := slow a (r.rephase (by decide))
    rw [←Ruler.add] at e
    exact e
  have e := Scan.written a (r.rephase (by decide))
  rw [←Ruler.add] at e
  exact e

theorem Ready.preview (h : Ready x i d) :
    Strip (run x 871) (i-323) 17 (flag d) := by
  have q := decidePath (h 1).1 (h 1).2.1
  intro k l
  have e := q k l
  rw [frame,show i-519-675+↑k+↑(871:Nat)=i-323+↑k by omega] at e
  exact e

theorem Ready.cell (h : Ready x i d) : run x 871 (i-307)=(!d) := by
  have q := h.preview 16 (by decide)
  rw [show i-323+↑(16:Nat)=i-307 by omega] at q
  exact q.trans (by cases d <;> decide)

theorem Ready.detect (h : Ready x i d) : (∃b,Mark (run x 871) (i-323) b) ↔ d=true := by
  constructor
  · rintro ⟨b,z⟩
    have e := (h.preview 16 (by decide)).symm.trans (z 16 (by decide))
    have f := (h.preview 0 (by decide)).symm.trans (z 0 (by decide))
    cases d <;> cases b <;> revert e f <;> decide
  intro l
  subst d
  exact ⟨false,h.preview⟩

private def probe := evolve (Plan.Packed.update 1 (Tap.middle .high)) 34

private theorem confirm :
    Ending.check 536 probe 34 (Tap.room .high) (Plan.Packed.update 1 (Tap.middle .high))
      (Tap.mask .high) (Tap.second .high false)=true := by decide +kernel

private theorem across : ∀i : Fin 17, probe.testBit (519+i.val)=(delayed true).testBit i.val :=
  by decide +kernel

private theorem quick (h : State.high.On x j) (p : Unary.Read x j State.high.phase) :
    Strip (frame x 522) (j-675) 17 (delayed true) := by
  have f : Has (view x (j-1194)) 0 1194 (Phase.body true State.high.phase) := by
    intro k l
    rw [view,Int.zero_add]
    exact (p k l).symm
  have u : Has (view x (j-1194)) (0+↑(1194:Nat)) State.high.width State.high.code := by
    intro k l
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (h k l).symm
  have w := Tap.left .high
  rw [Tap.before,Bool.and_eq_true,Bool.and_eq_true] at w
  have b := ((Ending.begin (f.append u)).advance w.1.1).1
  have z := (((Ending.begin b).step w.1.2).advance confirm).1
  rw [←Ruler.add,←Ruler.add,Tap.plane] at z
  intro k l
  have g := z (519+k) (by omega)
  rw [view,show j-1194+(0+↑(519+k:Nat))=j-675+↑k by omega] at g
  exact g.symm.trans (across ⟨k,l⟩)

theorem delayedPath (h : Tap.Core x j d) (p : Tally.Section.sample.On x j 531) :
    Strip (frame x 905) (j-675) 17 (delayed d) := by
  obtain ⟨a,b⟩ := h.exit
  have r := p.wait b
  cases d
  · have e := Scan.written a (r.rephase (by decide))
    rw [←Ruler.add] at e
    exact e
  have e := quick a (r.rephase (by decide))
  rw [←Ruler.add] at e
  exact e

theorem Ready.later (h : Ready x i d) :
    Strip (run x 905) (i-289) 17 (delayed d) := by
  have q := delayedPath (h 1).1 (h 1).2.1
  intro k l
  have e := q k l
  rw [frame,show i-519-675+↑k+↑(905:Nat)=i-289+↑k by omega] at e
  exact e

theorem Ready.wait (h : Ready x i d) : (∃b,Mark (run x 905) (i-289) b) ↔ d=false := by
  constructor
  · rintro ⟨b,z⟩
    have e := (h.later 16 (by decide)).symm.trans (z 16 (by decide))
    have f := (h.later 0 (by decide)).symm.trans (z 0 (by decide))
    cases d <;> cases b <;> revert e f <;> decide
  intro l
  subst d
  exact ⟨true,h.later⟩

theorem Ready.control (h : Ready x i d) (b : Bool) (n : Nat) :
    let y := run (put x i b) (9260*n+871)
    let z := run (put x i b) (9260*n+905)
    let j := i-3094*↑n
    y (j-307)=(!toggle b n) ∧ ((∃s,Mark y (j-323) s) ↔ toggle b n=true) ∧
    ((∃s,Mark z (j-289) s) ↔ toggle b n=false) := by
  dsimp only
  rw [run_add,run_add]
  have e := (h.edit b).go n
  exact ⟨e.cell,e.detect,e.wait⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
