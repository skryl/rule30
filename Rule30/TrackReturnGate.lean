import Rule30.TrackReturnTransfer

/-! One common receiver, contact and deadline for either choice.
The stage maker is applied to the selected input, so the installed
adapter need not be identical on cycle zero. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


open Solo.Gate (port Ready)
open TrackSync (replace changed)
variable {h : Nat} (v : Batch h) (b : Bool) (m n : Nat)

def Batch.raw :=
  Landing.source (Landing.start table (Weave.input (v.word b)) 0) (pin h) (v.capture m) n

theorem Batch.stage :
    (v.computer b m n).x=Solo.Gate.stage (v.capture m) n (v.raw b m n) := rfl

theorem Batch.signal :
    run (v.raw b m n) (v.capture m) (port (v.capture m) n)=b := by
  have z := v.late b m n
  rw [v.stage] at z
  exact (Solo.Gate.ready _ _ _).cell.symm.trans z

theorem Batch.window :
    Ready (run (v.computer b m n).x (v.capture m)) (port (v.capture m) n) b := by
  rw [v.stage]
  have f := Solo.Gate.ready (v.capture m) n (v.raw b m n)
  rw [v.signal b m n] at f;exact f

theorem Batch.westSame (a : Bool) :
    ∀i<port (v.capture m) n,run (v.computer b m n).x (v.capture m) i=
      run (v.computer a m n).x (v.capture m) i := by
  intro i l
  rw [v.stage,v.stage,Solo.Gate.restore,Solo.Gate.restore,Solo.Gate.dock,Solo.Gate.dock,if_pos l,if_pos l]

theorem Batch.alarm :
    let x := (v.computer b m n).x
    (Welcome.seen x ↔ Weave.Stops (machine payload).compile (false,v.word b)) ∧
    (Welcome.seen x ↔ Solo.Gate.heard x) ∧
    (b=false → Welcome.Arrival x (Welcome.arrival (v.capture m) n)) ∧
    (b=true → Welcome.quiet x) := by
  dsimp only
  rw [v.stage]
  have z := Welcome.selected (v.raw b m n) (v.capture m) n
  refine ⟨z.2.2.1.trans ?_,z.2.1,?_,?_⟩
  · rw [v.signal b m n]
    exact (v.allowed b).stops.symm
  · intro e;exact Welcome.send _ _ _ ((v.signal b m n).trans e)
  intro e;exact Welcome.control _ _ _ ((v.signal b m n).trans e)

theorem Batch.intervention (a : Bool) :
    let y := changed (v.computer b m n).x (v.capture m) (port (v.capture m) n) a
    Solo.Gate.Verdict (fun s => y s 0) (v.capture m) n a := by
  let t := v.capture m
  let j := port t n
  let x := (v.computer b m n).x
  let y := changed x t j a
  have r : Ready (run x t) j b := v.window b m n
  apply Solo.Gate.result (y:=y)
  · change Ready (changed x t j a t) j a
    rw [changed,if_neg (by omega),Nat.sub_self,run]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [replace,if_neg (by omega)]
      exact r.lower i hi
    · intro i hi
      rw [replace,if_neg (by omega)]
      exact r.patch i hi
    rw [replace,if_pos rfl]
  · intro i l
    unfold y changed
    rw [if_pos l]
    exact Solo.Gate.preceding t n (v.raw b m n) i l
  intro i
  unfold y changed
  rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,Nat.sub_self,run]

end Rule30.TrackReturn
