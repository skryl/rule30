import Rule30.FlareTidepoolStage

/-! The recorded movie includes every tick since initialization.
Every earlier eastern edit leaves the detector's past untouched.
In particular there is no restart of the detector between pulses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y z : Row} {a i j : Int} {t u n m k v : Nat}
open Quick.Seven.Library.Steer.Back (repair restore)
open Pin.Passage (Verdict)

def display (x : Row) (t u : Nat) (z : Row) (n : Nat) :=
  if n<u then run (install t x) n 2 else run z (n-u) 2

theorem Stage.report (h : Stage x t u y z) :
    Verdict (display x t u z) (run y (t-u) 6) (Pin.due t) := by
  have r := h.time
  obtain ⟨a,g⟩ := h.far
  let w := repair (install t x) u a z
  have splice : run w u=z := (restore g).1
  have point : run w t=run z (t-u) := by rw [←splice,←run_add,Nat.add_sub_of_le r]
  have p := h.port
  rw [←point] at p
  have q := Pin.cover (input x) t 6
  rw [←constructed x h.slot] at q
  have f := Pin.ready t
  have e : display x t u z=fun n => run w n 2 := by
    funext n
    rw [display]
    split
    · rw [f.exterior q (by omega : n≤t) _ (by decide),
        f.exterior p (by omega : n≤t) _ (by decide)]
    rw [←splice,←run_add,Nat.add_sub_of_le (by omega)]
  rw [e,←h.sample,←point]
  exact Pin.Passage.record p f

theorem Stage.quiet (h : Stage x t u y z) (l : u+n≤t) :
    run z n 2=run (install t x) (u+n) 2 := by
  have f := Pin.ready t
  have a : 2<Pin.place t-↑t+↑(u+n) := by have := f.1;omega
  have e := (h.advance l).lower (2-Pin.shift t 6) (by unfold Pin.shift;omega)
  rwa [Int.sub_add_cancel] at e

/-- Record the actual sequence through the next toggle rather than
splicing the past from the unedited orbit. -/
theorem Stage.through (h : Stage x t u y z) (l : u+n≤t) (w : Row) :
    display x t (u+n) w = fun k =>
      if k<u+n then display x t u z k else run w (k-(u+n)) 2 := by
  funext k
  rw [display,display]
  split
  · split
    · rfl
    rw [h.quiet (by omega),Nat.add_sub_of_le (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
