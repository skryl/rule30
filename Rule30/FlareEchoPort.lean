import Rule30.FlareEchoPlate

/-! After the split, the complete western stencil at the appointment
is unchanged. Only the eastern sample can affect the decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r v : Nat} {w b : Bool}
open Tidepool (input install Pool Opens)
open Center.Reverse renaming word → wrd

theorem Slot.slotAfter (s : Slot t u v k a) : Opens (t-(u+v+k)) := by
  have l := s.phase
  have h := s.aligned
  have e := s.timely
  unfold Opens at *
  omega

theorem Slot.agrees (g : Slot t u v k a) (x : Row) (w b : Bool) (n : Nat)
    (f : ∀j : Int,j<6-↑t+↑(u+v+k+n) →
      run (panel x t u v k a w b) n (j+Pin.shift t 6)=run (Tidepool.install t x) (u+v+k+n) (j+Pin.shift t 6))
    (e : u+v+k+n<t) (l : i≤6-↑t+↑(u+v+k+n)+1) :
    run (panel x t u v k a w b) n (i+Pin.shift t 6)=run (Tidepool.install t x) (u+v+k+n) (i+Pin.shift t 6) := by
  by_cases z : i<6-↑t+↑(u+v+k+n)
  · exact f i z
  have q := g.reset x w b
  have p := Tidepool.reset (Tidepool.pool x) (u+v+k) g.aligned
  rw [g.upper _ _ _ _ (by omega),Tidepool.preserved _ g.phase _ _ (by omega),run_add _ (u+v+k) n]
  exact Tidepool.past q p g.slotAfter n (by omega) _ (by omega)

theorem Slot.west (g : Slot t u v k a) (x : Row) (w b : Bool) (n : Nat)
    (e : u+v+k+n≤t) (l : i<6-↑t+↑(u+v+k+n)) :
    run (panel x t u v k a w b) n (i+Pin.shift t 6)=run (Tidepool.install t x) (u+v+k+n) (i+Pin.shift t 6) := by
  induction n generalizing i with
  | zero =>
    have r := g.remote
    have p := g.timely
    rw [run,panel,nearby _ _ _ (by omega),Nat.add_zero]
  | succ n ih =>
    have f {j : Int} := g.agrees (i:=j) x w b n (fun p h => ih (by omega) h) (by omega)
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
        show i+Pin.shift t 6-1=(i-1)+Pin.shift t 6 by omega,
        show i+Pin.shift t 6+1=(i+1)+Pin.shift t 6 by omega,
        f (j:=i-1) (by omega),f (j:=i) (by omega),f (j:=i+1) (by omega)]

theorem Slot.boundary (g : Slot t u v k a) (x : Row) (w b : Bool) (h : i<Pin.place t) :
    run (panel x t u v k a w b) (t-(u+v+k)) i=run (Tidepool.install t x) t i := by
  have e := Nat.add_sub_of_le g.timely
  have q := g.west x w b (i:=i-Pin.shift t 6) (t-(u+v+k)) (by omega) (by unfold Pin.shift;omega)
  rwa [Int.sub_add_cancel,e] at q

theorem Slot.port (g : Slot t u v k a) (x : Row) (w b : Bool) :
    Pin.Port (run (panel x t u v k a w b) (t-(u+v+k))) (Pin.place t) := by
  have q := Pin.cover (input x) t 6
  rw [←Tidepool.constructed x g.phase] at q
  constructor
  · intro i h
    rw [g.boundary _ _ _ (by omega),q.1 _ h]
  rw [←q.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j<9
  · rw [Center.word_bit _ _ b,Center.word_bit _ _ b,g.boundary _ _ _ (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d)]


theorem Slot.read (s : Slot t u v k a) (x : Row) (w b : Bool) :
    run (panel x t u v k a w b) (t-(u+v+k)) (Pin.place t)=
      run (source x u v k a w b) (t-(u+v+k)) 6 := by
  have l := s.timely
  have q := s.upper x w b (i:=6) (t-(u+v+k)) (by omega)
  rwa [show 6+Pin.shift t 6=Pin.place t by unfold Pin.shift;omega] at q

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
