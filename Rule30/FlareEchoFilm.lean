import Rule30.FlareEchoPort
import Rule30.FlarePinMovie

/-! Count every reading from initialization. A trial starts from the
ordinary row, makes a single finite edit at the later tick, and runs
Rule 30 normally thereafter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r v : Nat} {w b : Bool}
open Tidepool (input install Pool Opens)
open Center.Reverse renaming word → wrd
open Quick.Seven.Library.Steer.Back (repair restore)
open Pin.Passage (Verdict)

def film (x : Row) (u v : Nat) (a : Int) (w b : Bool) (n : Nat) :=
  if n<u+v then run x n 2 else run (cut x u v a w b) (n-(u+v)) 2

theorem unedited (x : Row) (u v : Nat) (a : Int) :
    film x u v a true true=(fun n => run x n 2) := by
  funext n
  rw [film,ordinary]
  split
  · rfl
  rw [←run_add,Nat.add_sub_of_le (by omega)]

private def witness (x : Row) (u v : Nat) (a : Int) (w b : Bool) :=
  repair x (u+v) (a+↑v) (cut x u v a w b)

private theorem splice (x : Row) (u v : Nat) (a : Int) (w b : Bool) :
    run (witness x u v a w b) (u+v)=cut x u v a w b :=
  (restore (x:=x) (t:=u+v) (r:=a+↑v) (y:=cut x u v a w b)
    (fun _ h => east _ _ _ _ _ _ h)).1

private theorem endpoint (s : Slot t u v k a) (x : Row) (w b : Bool) :
    run (witness (Tidepool.install t x) u v (a+Pin.shift t 6) w b) t=
      run (panel x t u v k a w b) (t-(u+v+k)) := by
  rw [panel,later,←run_add,←splice,←run_add,
    ←Nat.add_assoc,Nat.add_sub_of_le s.timely]

theorem Slot.verdict (s : Slot t u v k a) (x : Row) (w b : Bool) :
    Verdict (film (Tidepool.install t x) u v (a+Pin.shift t 6) w b)
      (run (source x u v k a w b) (t-(u+v+k)) 6) (Pin.due t) := by
  have z := Pin.ready t
  have h := Pin.cover (input x) t 6
  rw [←Tidepool.constructed x s.phase] at h
  have q := s.port x w b
  rw [←endpoint s] at q
  have eq : film (Tidepool.install t x) u v (a+Pin.shift t 6) w b=
      fun n => run (witness (Tidepool.install t x) u v (a+Pin.shift t 6) w b) n 2 := by
    funext n
    rw [film]
    split
    · have l := s.timely
      rw [z.exterior h (by omega : n≤t) _ (by decide),
          z.exterior q (by omega : n≤t) _ (by decide)]
    rw [←splice,←run_add,Nat.add_sub_of_le (by omega)]
  have f := Pin.Passage.record q z
  rw [endpoint s,s.read] at f
  rw [eq]
  exact f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
