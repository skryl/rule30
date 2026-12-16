import Rule30.CyclicScanChimeFork

/-! A common low nineteen-bit prefix suffices at each seam. Branch on the twentieth bit, with arbitrary cells beyond it. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)
variable {x : Row} {k t a n p : Nat} {w : List Bool}

def openCheck (p : Nat) := decide ((roll (packet p) 3).testBit 37=false ∧
  ∀i : Fin 10, tap p i.val=(0x390:Nat).testBit i.val)

set_option maxHeartbeats 20000000 in
theorem permits : ∀i : Fin seam.count,
    19≤seam.width i.val ∧ openCheck (seam.value i.val%2^19)=true ∧
      openCheck (2^19+seam.value i.val%2^19)=true := by decide +kernel

theorem closedCheck :
    (roll (packet (body middle 0)) 3).testBit 37=true ∧
    (∀i : Fin 24, tap (body middle 0) i.val=(0x859ec6:Nat).testBit i.val) ∧
    (∀i : Fin 20, (roll (flipped (body middle 0)) 20).testBit i.val=
      decide (i.val%2=1)) := by decide +kernel

theorem combine (e : Calibrated x k w) (l : Lower x k w.length)
    (h : k≤w.count true)
    (q : Strip (frame x (stop k w.length)) (Difference.gate k w.length) n p) :
    Strip (run x (stop k w.length)) (-46) (32+n) (packet p) := by
  have z : Strip (run x (stop k w.length)) (-14) n p := by
    intro i hi
    have b := q i hi
    rw [frame,Difference.gate,show -14-↑(stop k w.length)+↑i+↑(stop k w.length)=
        -14+↑i by omega] at b
    exact b
  exact join (bank e l h) z (by decide)

theorem opened (e : Calibrated x k w) (l : Lower x k w.length)
    (h : w.count true=k) :
    run x (stop k w.length+3) (-6)=false ∧
    ∀t, t<10 → fork x (stop k w.length) (stop k w.length+t) (-4)=
        (0x390:Nat).testBit t := by
  obtain ⟨i,hi,c⟩ := Difference.exactTime e h
  have z := permits ⟨i,hi⟩
  have r := c.trim (m:=19) z.1 rfl
  suffices ∃p,Strip (run x (stop k w.length)) (-46) (32+20) (packet p) ∧
      openCheck p=true by
    obtain ⟨p,g,b⟩ := this
    rw [openCheck,decide_eq_true_eq] at b
    refine ⟨(gateRead (by decide) g).trans b.1,?_⟩
    intro t ht
    exact (trace g (by omega) (by omega)).trans (b.2 ⟨t,ht⟩)
  rcases r.branch with d|d <;> rw [Nat.mod_mod] at d
  · exact ⟨_,combine e l (by omega) d,z.2.1⟩
  exact ⟨_,combine e l (by omega) d,z.2.2⟩

end Rule30.CyclicScan.Chime
