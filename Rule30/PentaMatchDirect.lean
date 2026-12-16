import Rule30.PentaMatchBoot
import Rule30.PentaMatchShared
import Rule30.PentaVeilPrior

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 4000000

open Queue.Flare

/-- Both variants arm directly on the command's low cell. -/
def direct (b : Bool) := Inverter.connect (raw b) 97120 97081
def selfStart (b : Bool) := Inverter.connect (Boot.raw b) 129888 129849

theorem rawContact (b : Bool) :
    run (direct b) 97120 3108082=b ∧ run (direct b) 97121 3108081=(!b) := by
  rw [direct,←show Inverter.place 97120=3108082 by decide +kernel,
      ←show Inverter.place 97120-1=3108081 by decide +kernel,Inverter.reads,
      Inverter.physical,same]
  exact ⟨rfl,rfl⟩

theorem directAlarm (b : Bool) :
    Column.detects (direct b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [direct,Inverter.detects,same,halts]

theorem directHigh (b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (direct b) u ↔ b=false ∧ 6313280=u := by
  rw [direct,Inverter.heard,same,show Inverter.due 97120=6313280 by decide +kernel]

theorem directForever : ∀u, run (direct true) u 2=Column.Heartbeat.high 0 u :=
  Inverter.permanent (same true)

theorem directToggle (b : Bool) :
    Column.detects (Inverter.changed (raw b) 97120 97081) ↔ b=true := by
  rw [Inverter.flipped,same]

theorem directPreserved (b : Bool) (i : Fin 4) :
    run (direct b) (epoch b i.val) (site b i.val+Inverter.shift 97120 97081)=
      (tape b i.val).head?.getD false := by
  rw [direct,Inverter.original]
  · exact sample b i
  have : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
  unfold site;omega

theorem directWrites (b : Bool) (i : Fin 2) :
    run (direct b) 64352 (-↑(dist (2+i.val))+64352+Inverter.shift 97120 97081)=
      value b (2+i.val) := by
  have a : dist (2+i.val)≤39 :=
    (show ∀j : Fin 2,dist (2+j.val)≤39 by decide) i
  rw [direct,Inverter.original _ _ _ _ _ (by omega),actual]
  have f := Veil.measured q 2 (phase b) 2 2 i.val (by decide) i.isLt
  let j : Fin 4 := ⟨2+i.val,by omega⟩
  have g : Veil.mask q 2 (phase b) (2+i.val)=value b (2+i.val) := masks b j
  have t : q.tap (Veil.rank (2+i.val))= -↑(dist (2+i.val)) := taps j
  rw [g,Veil.key_literal,t,stepSize,show 32*Veil.due 2 2 2=64352 by decide +kernel] at f
  exact f



theorem bootContact (b : Bool) :
    run (selfStart b) 129888 4156740=b ∧ run (selfStart b) 129889 4156739=(!b) := by
  rw [selfStart,←show Inverter.place 129888=4156740 by decide +kernel,
      ←show Inverter.place 129888-1=4156739 by decide +kernel,Inverter.reads,
      Inverter.physical,Boot.same]
  exact ⟨rfl,rfl⟩

theorem bootAlarm (b : Bool) :
    Column.detects (selfStart b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [selfStart,Inverter.detects,Boot.same,halts]

theorem bootHigh (b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (selfStart b) u ↔ b=false ∧ 8443364=u := by
  rw [selfStart,Inverter.heard,Boot.same,show Inverter.due 129888=8443364 by decide +kernel]

theorem bootForever : ∀u, run (selfStart true) u 2=Column.Heartbeat.high 0 u :=
  Inverter.permanent (Boot.same true)

theorem bootToggle (b : Bool) :
    Column.detects (Inverter.changed (Boot.raw b) 129888 129849) ↔ b=true := by
  rw [Inverter.flipped,Boot.same]

theorem bootPreserved (b : Bool) (i : Fin 4) :
    run (selfStart b) (Boot.epoch b i.val) (Boot.site b i.val+Inverter.shift 129888 129849)=
      (tape b i.val).head?.getD false := by
  rw [selfStart,Inverter.original]
  · exact Boot.sample b i
  have : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
  unfold Boot.site;omega

theorem bootWrites (b : Bool) (i : Fin 2) :
    run (selfStart b) 64352 (-↑(dist (2+i.val))+64352+Inverter.shift 129888 129849)=
      Boot.value b (2+i.val) := by
  have a : dist (2+i.val)≤39 :=
    (show ∀j : Fin 2,dist (2+j.val)≤39 by decide) i
  rw [selfStart,Inverter.original _ _ _ _ _ (by omega),Boot.actual]
  have f := Veil.measured q 2 (Boot.phase b) 2 2 i.val (by decide) i.isLt
  let j : Fin 4 := ⟨2+i.val,by omega⟩
  have g : Veil.mask q 2 (Boot.phase b) (2+i.val)=Boot.value b (2+i.val) := Boot.masks b j
  have t : q.tap (Veil.rank (2+i.val))= -↑(dist (2+i.val)) := taps j
  rw [g,Veil.key_literal,t,stepSize,show 32*Veil.due 2 2 2=64352 by decide +kernel] at f
  exact f



/-- The two length bits survive on this same row starting at time zero. -/
theorem bootFlags (b : Bool) (i : Fin 2) :
    let t := q.P*Veil.Boot.seek i.val
    run (selfStart b) t (q.tap (Veil.Boot.ray i.val)+↑t+Inverter.shift 129888 129849)=
      Veil.Boot.last 2 i.val := by
  dsimp only
  have e : q.tap (Veil.rank 3)= -39 := taps 3
  have v := q.decreasing (show Veil.Boot.ray i.val<Veil.rank 3 by
    unfold Veil.Boot.ray Veil.rank;omega)
  rw [selfStart,Inverter.original _ _ _ _ _ (by omega)]
  exact Veil.Boot.signal q (input b) i.val i.isLt


end Rule30.Penta.Match
