import Rule30.QueueVetoDistinctWall

/-! A finite series of remote diagnostics can be read at one common
station, including uninterrupted coverage of the gaps and infinite
future. A natural series has no interventions. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open Center (word_bit)
open Center.Reverse (short)

variable {x y z : Row} {D u : Nat}

theorem linked (g : Tidepool.Opens D) (z : Row) (ss : List Shot) (l : u≤D) :
    Match z D u (Series.movie 0 ss (Tidepool.input z) u)
      (Series.movie (shift D) ss (Tidepool.install D z) u) := by
  simpa only [Nat.zero_add] using
    (Match.start z g).series (n:=u) g (Tidepool.pool z) rfl (by omega) ss

theorem Match.port (h : Match z D D x y) (g : Tidepool.Opens D) :
    Pin.Port y (Pin.place D) := by
  have q := Pin.cover (Tidepool.input z) D 6
  rw [←Tidepool.constructed z g] at q
  have l (a : Int) (b : a<Pin.place D) : y a=run (Tidepool.install D z) D a := by
    have e := h.west (a-shift D) (by unfold shift Pin.shift edge;omega)
    rwa [Int.sub_add_cancel] at e
  constructor
  · intro k r
    rw [l k (by omega),q.1 k r]
  rw [←q.2]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases v : k<9
  · rw [word_bit _ _ v,word_bit _ _ v,l _ (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt v)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d)]

theorem Match.endBit (h : Match z D D x y) : y (Pin.place D)=x 6 := by
  have e := h.east 6 (by unfold edge;omega)
  rwa [show 6+shift D=Pin.place D by unfold shift Pin.shift;omega] at e

theorem verdict (g : Tidepool.Opens D) (z : Row) (ss : List Shot) (l : Series.time ss≤D) :
    Verdict (fun t => Series.movie (shift D) ss (Tidepool.install D z) t 2)
      (Series.movie 0 ss (Tidepool.input z) D 6) (Pin.due D) := by
  have h := linked g z ss (Nat.le_refl D)
  obtain ⟨w,e⟩ := h.prior
  have p : Pin.Port (run w D) (Pin.place D) := by rw [e];exact h.port g
  have f := Pin.Passage.record p (Pin.ready D)
  rw [e,h.endBit] at f
  suffices (fun t => Series.movie (shift D) ss (Tidepool.install D z) t 2)=
      fun t => run w t 2 by rwa [this]
  funext t
  by_cases d : t≤D
  · have a := (linked g z ss d).west (2-shift D) (by unfold edge shift Pin.shift Pin.place;omega)
    rw [Int.sub_add_cancel] at a
    have b := Pin.cover (Tidepool.input z) D 6
    rw [←Tidepool.constructed z g] at b
    rw [a,(Pin.ready D).exterior b d _ (by decide),(Pin.ready D).exterior p d _ (by decide)]
  rw [Series.late _ _ _ (by omega),show t=D+(t-D) by omega,run_add w,e,
    Series.late _ _ _ l,←run_add,show D+(t-D)-Series.time ss=D-Series.time ss+(t-D) by omega]

end Rule30.QueueVeto.Distinct
