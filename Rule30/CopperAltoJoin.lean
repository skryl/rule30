import Rule30.CopperAltoSupply

/-! An earlier literal read and an exact-time polarity check on the same moving execution. A physical low at −3 corresponds exactly to a high head on that run. This synchronization is preloaded, without a causal route from east to west. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

open Queue (launch skip)
open Track.Latch.Bell (exact_date)
open ForwardLoom.Spur
variable {p : CTS.Program} {w : Word}

def readout (c : Carrier) (p : CTS.Program) (w : Word) (i : Nat) :=
  run c.row (direct c p w i) (point c i (direct c p w i))

def pulse (x : Row) (n : Nat) := frame x n (-3)=false

theorem moment (e : line p w i≠[]) :
    Solo.time p w i=(Solo.plate p w).P*(age p w i+skip (3*i) false+Solo.pause i)+1 := by
  rw [Solo.time,Solo.tickAt,Solo.moment,Solo.same p w e,(Walker.follows p w i e).1]
  rfl

theorem before (g : Meter.wide p) (s : Supply) (e : line p w i≠[]) :
    whenAt (carrier p w g s) p w i<direct (carrier p w g s) p w i ∧
      direct (carrier p w g s) p w i≤Solo.time p w i := by
  let c := carrier p w g s
  rw [moment e]
  constructor
  · apply Nat.add_lt_add_right
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (Queue.positive ..)) c.positive
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have z : skip (3*i) (polarity c.clock (3*i))≤skip (3*i) false := by
    cases polarity c.clock (3*i) <;> simp [skip]
  exact Nat.le_trans (Nat.add_le_add_left z _) (Nat.le_add_right _ _)

theorem contrast (g : Meter.wide p) (s : Supply) (e : line p w i≠[]) :
    let c := carrier p w g s
    run c.row (Solo.time p w i) (point c i (Solo.time p w i))=
      (polarity c.clock (3*i) ^^ readout c p w i) := by
  let c := carrier p w g s
  change Ruler.frame c.row (Solo.time p w i) (c.clock.tap (3*i+1))=(_ ^^ _)
  rw [readout,raw _ _ _ e,moment e]
  change Ruler.frame c.row (c.period*(_+_+_)+1) _=_
  rw [←c.clockAt]
  have z := c.clock.periodic (age p w i+skip (3*i) false) (3*i+2)
    (Solo.waits (i%8)) (c.clock.tap (3*i+1)) (c.clock.decreasing (by omega))
  change c.clock.row (age p w i+skip (3*i) false+Solo.pause i) _=_ at z
  rw [z]
  obtain ⟨b,t,f⟩ := List.exists_cons_of_ne_nil e
  rw [age,heads,f]
  exact contact ..

theorem pin_iff (h : Emitter P v H) (n : Nat) :
    pulse (sheet P v) n ↔ ∃i,524288*n=524287+Solo.contact P v i ∧
      readout (assembled h) (table P) (Weave.input v) i=true := by
  have a : pulse (sheet P v) n ↔ wireBits P v n=true := by
    rw [pulse,sheet,physical (western _ _ _)]
    simp
  rw [a,wireBits,Track.Latch.Bell.contact (Solo.schedule h)]
  have e (i : Nat) :
      readout (assembled h) (table P) (Weave.input v) i=true ↔ ∃m,Solo.marked P v m=i := by
    have a : line (table P) (Weave.input v) i≠[] := h.ongoing i
    rw [readout,raw _ _ _ a,Solo.high_only h,Solo.actual _ _ a]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Solo.marked P v j,exact_date (Solo.schedule h) j,(e _).mpr ⟨j,rfl⟩⟩
  rintro ⟨i,l,b⟩
  obtain ⟨j,rfl⟩ := (e i).mp b
  refine ⟨j,Nat.eq_of_mul_eq_mul_left (by decide : 0<524288) ?_⟩
  rw [exact_date (Solo.schedule h),l]
  rfl

end Rule30.Copper.Alto
