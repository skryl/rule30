import Rule30.TrackChimeCrossbarOverwrite

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! The cell at J+27, tick 11 decides the station's fate.
Forcing this cell high or low controls the entire return path,
even on inputs for which the unmodified gate would disagree. -/

open Packet (Has evolve agree)
open Plan.Packed (join)
open Steer.Motor.Signal (matchAt heard arrives plateQuiet)

def duration (z : Bool) := if z then 131 else 55
def move (z : Bool) : Int := if z then -12 else 6
def len (z : Bool) := if z then 146 else 240
def piece (z : Bool) : Nat :=
  if z then 0xc2ce63b339da4ee725f91cfe07d381842e61
  else 0x30b398ecce7693b9c97e473f81f4e0610b9859cc76673b49dce4bf239fc0

private theorem plate : ∀z,∀i : Fin (len z),
    (piece z).testBit i.val=Steer.base (↑i.val-↑(len z)) := by decide +kernel

private theorem verified : ∀a b z,agree (len z+Steer.width (!z))
    (evolve (code a b z) (duration z))
    (join 1 (len z) (piece z) (Steer.body (!z)))=true := by decide +kernel

variable (m r : Nat) (a b z : Bool)

theorem initial (i : Int) (l : i<↑(J r)-11) :
    overwrite m r a b z i=Steer.wall (↑(J r)+1) i := by
  rw [overwrite,Crank.set,if_neg (by omega)]
  have q : run (install m r a b) 11 i=run (Steer.wall (J r)) 11 i :=
    light_cone (fun t _ _ => (ready m r a b).head.rail t (by omega))
  rw [q,Steer.run_wall,Steer.wall,Steer.wall,Steer.base,Steer.base]
  congr 2;omega

theorem directed :
    Steer.Present (run (overwrite m r a b z) (duration z)) (↑(J r)+move z) (!z) := by
  have v := (edited m r a b z).after (m:=len z+Steer.width (!z))
    (duration z) (by cases z <;> decide)
  obtain ⟨lo,hi⟩ := (v.replace (Nat.le_refl _) (verified a b z)).split
  have eq : (↑(J r):Int)-289+↑(duration z)+↑(len z)=↑(J r)+move z := by
    cases z <;> simp [duration,len,move] <;> omega
  rw [eq] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases t : i<↑(J r)-289+↑(duration z)
  · have q : run (overwrite m r a b z) (duration z) i=
        run (Steer.wall (↑(J r)+1)) (duration z) i := by
      apply light_cone
      intro j _ h
      have : duration z≤131 := by cases z <;> decide
      exact initial _ _ _ _ _ j (by omega)
    rw [q,Steer.run_wall,Steer.wall,Steer.wall,Steer.base,Steer.base]
    congr 2
    cases z <;> simp only [move,duration,↓reduceIte,Bool.false_eq_true] <;> omega
  let k := (i-(↑(J r)-289+↑(duration z))).toNat
  have x : ↑(J r)-289+↑(duration z)+↑k=i ∧ k<len z := by unfold k;omega
  have e := lo k x.2
  rw [x.1,plate z ⟨k,x.2⟩] at e
  rw [←e,Steer.wall]
  congr 1; dsimp;omega

theorem imposedSilent (t : Nat) :
    run (overwrite m r a b false) t 0=run (Steer.wall (↑(J r)+1)) t 0 := by
  have := modulus r
  by_cases h : t<55
  · exact light_cone (fun i _ _ => initial m r a b false i (by omega))
  let k := (t-55)/11
  let d := (t-55)%11
  have e : t=55+11*k+d ∧ d<11 := by unfold k d;omega
  have q := (directed m r a b false).repeat k
  change Steer.Present (run (run (overwrite m r a b false) 55) (11*k))
      (↑(J r)+6+1*↑k) true at q
  rw [e.1,run_add,run_add,q.shield _ _ (by omega),Steer.run_wall]
  unfold Steer.wall Steer.base
  congr 2;omega

theorem causal : heard (overwrite m r a b z) ↔ z=true := by
  have := modulus r
  cases z
  · refine iff_of_false ?_ (by decide)
    rintro ⟨t,h⟩
    apply plateQuiet (↑(J r)+1) t
    unfold matchAt at *
    simpa only [imposedSilent] using h
  have q : Steer.Present (run (overwrite m r a b true) 131) (↑(J r)-12) false :=
    directed m r a b true
  obtain ⟨t,_,h⟩ := arrives q (by omega)
  exact iff_of_true ⟨131+t,(Steer.Motor.Signal.delay _ _).mpr h⟩ rfl

end Rule30.TrackChime.Crossbar
