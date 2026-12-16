import Rule30.FlareTidepoolPatch

/-! A single intervention on the eastern source can be tested at
the source alone. The installed detector reports exactly that bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r d : Nat}

def edited (x : Row) (t u : Nat) (a : Int) :=
  run (Quiet.Beam.veto (input x) u a) (t-u) 6

theorem Recovery.read (g : Recovery t u k a) (x : Row) :
    run (patch x t u k a) (t-(u+k)) (Pin.place t)=edited x t u a := by
  have l := g.early
  have q := g.east x (i:=6) (t-(u+k)) (by omega)
  rwa [show 6+Pin.shift t 6=Pin.place t by unfold Pin.shift;omega,
    probe,←run_add,show k+(t-(u+k))=t-u by omega] at q

theorem Recovery.boundary (g : Recovery t u k a) (x : Row) (h : i<Pin.place t) :
    run (patch x t u k a) (t-(u+k)) i=run (install t x) t i := by
  have e := Nat.add_sub_of_le g.early
  have q := g.west x (i:=i-Pin.shift t 6) (t-(u+k)) (by omega) (by unfold Pin.shift;omega)
  rwa [Int.sub_add_cancel,e] at q

theorem Recovery.port (g : Recovery t u k a) (x : Row) :
    Pin.Port (run (patch x t u k a) (t-(u+k))) (Pin.place t) := by
  have q := Pin.cover (input x) t 6
  rw [←constructed x g.slot] at q
  constructor
  · intro i h
    rw [g.boundary _ (by omega),q.1 _ h]
  rw [←q.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j<9
  · rw [word_bit _ _ b,word_bit _ _ b,g.boundary _ (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d)]

theorem Recovery.alarm (g : Recovery t u k a) (x : Row) :
    Column.detects (patch x t u k a) ↔ edited x t u a=true := by
  rw [Pin.alarm g.fits (g.port x),g.read]

theorem Recovery.forever (g : Recovery t u k a) (h : edited x t u a=false) :
    ∀v,run (patch x t u k a) v 2=Column.Heartbeat.high 0 v :=
  Column.Heartbeat.forever (g.fits.ready (g.port x))
    (Pin.shut g.fits (g.port x) ((g.read x).trans h))

theorem Recovery.heard (g : Recovery t u k a) (x : Row) (v : Nat) :
    Column.Heartbeat.breaks (patch x t u k a) v ↔
      edited x t u a=true ∧ Pin.due t=u+k+v := by
  have l := g.early
  have q := g.fits.ready (g.port x)
  have p := (Pin.ready t).1
  constructor
  · intro e
    have y := (Column.Heartbeat.first_miss q).mp e
    have z := (g.alarm x).mp ((Column.equivalence q).mpr y.rings)
    have h := (Pin.trigger g.fits (g.port x) ((g.read x).trans z)).unique y
    exact ⟨z,by unfold Pin.due;omega⟩
  rintro ⟨z,h⟩
  have f := (Pin.arrival g.fits (g.port x) ((g.read x).trans z)).2
  rwa [show t-(u+k)+2*(Pin.place t).toNat-3=v by unfold Pin.due at h;omega] at f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
