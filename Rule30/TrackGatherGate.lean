import Rule30.TrackGatherMount

/-! At equal width both the alarm contact and the entire half-line
to its west are installed for one common time. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start period
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open Solo.Gate (port)
open TrackReturn (transfer)
open Queue.Flare.Focus.Path (elapsed)

variable {h : Nat} (v : Batch h) (b : Bool) (m n : Nat)

def raw := Landing.source (board v b) (pin h) (capture h m) n

theorem stage :
    (computer v b m n).x=Solo.Gate.stage (capture h m) n (raw v b m n) := rfl

theorem signal :
    run (raw v b m n) (capture h m) (port (capture h m) n)=b := by
  have z := late v b m n
  rw [stage] at z
  exact (Solo.Gate.ready _ _ _).cell.symm.trans z

theorem westSame (u : Batch h) (a : Bool) :
    ∀i<port (capture h m) n,run (computer v b m n).x (capture h m) i=
      run (computer u a m n).x (capture h m) i := by
  intro i l
  rw [stage,stage,Solo.Gate.restore,Solo.Gate.restore,Solo.Gate.dock,Solo.Gate.dock,if_pos l,if_pos l]

theorem alarm :
    let x := (computer v b m n).x
    (Welcome.seen x ↔ Weave.Stops (machine payload).compile (false,v.word b)) ∧
    (Welcome.seen x ↔ Solo.Gate.heard x) ∧
    (b=false → Welcome.Arrival x (Welcome.arrival (capture h m) n)) ∧
    (b=true → Welcome.quiet x) := by
  dsimp only
  rw [stage]
  have z := Welcome.selected (raw v b m n) (capture h m) n
  refine ⟨z.2.2.1.trans ?_,z.2.1,?_,?_⟩
  · rw [signal v b m n]
    exact (v.allowed b).stops.symm
  · intro e;exact Welcome.send _ _ _ ((signal v b m n).trans e)
  intro e;exact Welcome.control _ _ _ ((signal v b m n).trans e)

theorem inside :
    let E := elapsed table (Weave.input (v.word b))
    period h*E (index h)<earlyAt v b ∧ earlyAt v b<period h*E (index h+1) ∧
    earlyAt v b<capture h m := by
  have p : 0<period h := Nat.two_pow_pos _
  exact ⟨Nat.mul_lt_mul_of_pos_left (span v b).1 p,Nat.mul_lt_mul_of_pos_left (span v b).2 p,
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (before v b m) (Nat.le_add_left _ (jump h))) p⟩

def point := (computer v b m n).tap (pin h)+↑(earlyAt v b)

theorem transferAt (z : Row) (e : ∀j>point v b m n,z j=run (computer v b m n).x (earlyAt v b) j) :
    run z (capture h m-earlyAt v b) (port (capture h m) n)=z (point v b m n) := by
  let x := (computer v b m n).x
  let i := point v b m n
  let d := capture h m-earlyAt v b
  have f : earlyAt v b+d=capture h m := Nat.add_sub_of_le (Nat.le_of_lt (inside v b m).2.2)
  have g : i+↑d=port (capture h m) n := by
    rw [←placed v b m n]
    unfold i point;omega
  have a : run (run x (earlyAt v b)) d (i+↑d)=run x (earlyAt v b) i := by
    rw [←run_add,f,g]
    exact (late v b m n).trans (source v b m n).symm
  rw [←g]
  exact transfer _ _ _ _ e a

end Rule30.TrackGather
