import Rule30.FlareTidepoolEdited
import Rule30.FlarePinMovie

/-! Include every tick, even before an intervention on the moving
singleton. Passage.witness is a preimage used only to prove the
identity of the stationary readings in the intervened trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r d : Nat}
open Pin.Passage (movie witness Verdict)

theorem Recovery.splice (g : Recovery t u k a) (x : Row) :
    run (witness (install t x) u (a+Pin.shift t 6)) t=
      run (patch x t u k a) (t-(u+k)) := by
  rw [patch,←run_add,←Pin.Passage.splice,←run_add,
    ←Nat.add_assoc,Nat.add_sub_of_le g.early]

theorem Recovery.movie (g : Recovery t u k a) (x : Row) :
    Verdict (Pin.Passage.movie (install t x) u (a+Pin.shift t 6))
      (edited x t u a) (Pin.due t) := by
  have z := Pin.ready t
  have w := Pin.cover (input x) t 6
  rw [←constructed x g.slot] at w
  have q := g.port x
  rw [←g.splice] at q
  have eq : Pin.Passage.movie (install t x) u (a+Pin.shift t 6)=
      fun v => run (witness (install t x) u (a+Pin.shift t 6)) v 2 := by
    funext v
    rw [Pin.Passage.movie]
    split
    · have l := g.early
      rw [z.exterior w (by omega : v≤t) _ (by decide),
          z.exterior q (by omega : v≤t) _ (by decide)]
    rw [←Pin.Passage.splice,←run_add,Nat.add_sub_of_le (by omega)]
  have h := Pin.Passage.record q z
  rw [g.splice,g.read] at h
  rw [eq]
  exact h

theorem movieRecord (x : Row) (l : Opens t) :
    Verdict (fun v => run (install t x) v 2) (sample x t) (Pin.due t) := by
  have w := Pin.cover (input x) t 6
  have h := Pin.Passage.record w (Pin.ready t)
  rw [Pin.reads,←constructed x l] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
