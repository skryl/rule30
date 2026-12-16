import Rule30.FlareTidepoolReset

/-! An intervention in the eastern computation propagates through
the selected aperture. All cells west of the aperture are preserved
at its scheduled tick, even on the altered trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r d : Nat}

/-- Source-only intervention, evolved to the restart tick. -/
def probe (x : Row) (u k : Nat) (a : Int) :=
  run (Quiet.Beam.veto (input x) u a) k

/-- The same intervention, translated into the installed row. -/
def patch (x : Row) (t u k : Nat) (a : Int) :=
  run (Quiet.Beam.veto (install t x) u (a+Pin.shift t 6)) k

theorem Recovery.east (g : Recovery t u k a) (x : Row) (v : Nat)
    (e : 6-↑t+↑(u+k+v)≤i) :
    run (patch x t u k a) v (i+Pin.shift t 6)=run (probe x u k a) v i := by
  rw [patch,probe,←run_add,←run_add]
  have r : 6-↑t+↑u+↑(k+v)≤i := by omega
  clear e
  generalize k+v=n at *
  induction n generalizing i with
  | zero =>
    rw [run,run,Quiet.Beam.veto,Quiet.Beam.veto,
      preserved x g.slot u i (by omega)]
    simp only [show i+Pin.shift t 6=a+Pin.shift t 6 ↔ i=a by omega]
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,
        show i+Pin.shift t 6-1=(i-1)+Pin.shift t 6 by omega,
        show i+Pin.shift t 6+1=(i+1)+Pin.shift t 6 by omega,
        ih (i:=i-1) (by omega),ih (i:=i) (by omega),ih (i:=i+1) (by omega)]

theorem Recovery.agrees (g : Recovery t u k a) (x : Row) (v : Nat)
    (f : ∀j : Int,j<6-↑t+↑(u+k+v) →
      run (patch x t u k a) v (j+Pin.shift t 6)=run (install t x) (u+k+v) (j+Pin.shift t 6))
    (e : u+k+v<t) (l : i≤6-↑t+↑(u+k+v)+1) :
    run (patch x t u k a) v (i+Pin.shift t 6)=run (install t x) (u+k+v) (i+Pin.shift t 6) := by
  by_cases z : i<6-↑t+↑(u+k+v)
  · exact f i z
  have q := resetAfter (pool x) g.aligned g.remote
  have p := reset (pool x) (u+k) g.aligned
  rw [g.east _ _ (by omega),preserved _ g.slot _ _ (by omega),run_add _ (u+k) v]
  exact past q p g.slotAfter v (by omega) _ (by omega)

theorem Recovery.west (g : Recovery t u k a) (x : Row) (v : Nat)
    (e : u+k+v≤t) (l : i<6-↑t+↑(u+k+v)) :
    run (patch x t u k a) v (i+Pin.shift t 6)=run (install t x) (u+k+v) (i+Pin.shift t 6) := by
  induction v generalizing i with
  | zero =>
    have r := g.remote
    rw [run,patch,clear _ _ _ (by omega),Nat.add_zero]
  | succ v ih =>
    have f {j : Int} := g.agrees (i:=j) x v (fun p h => ih (by omega) h) (by omega)
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
        show i+Pin.shift t 6-1=(i-1)+Pin.shift t 6 by omega,
        show i+Pin.shift t 6+1=(i+1)+Pin.shift t 6 by omega,
        f (j:=i-1) (by omega),f (j:=i) (by omega),f (j:=i+1) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
