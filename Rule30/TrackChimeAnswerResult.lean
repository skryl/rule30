import Rule30.TrackChimeAnswerQuery

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! The physical queried value and the logical imbalance are
separate functions on general streams. A protocol must prove
their agreement and the existence of an active block. -/

def Valid (v : Stream) (z : Bool) :=
  query v=some z ∧ (z=true ↔ up v≠down v)

variable {v : Stream} {z : Bool} {r : Nat}
variable (h : fits v.length r) (g : Valid v z)
include h g

theorem Valid.reply : ∃t,First (install v r) z t := (setup r h).answer.mpr g.1

theorem Valid.station (b : Bool) : (∃t,First (install v r) b t) ↔ b=z := by
  rw [(setup r h).answer,g.1]
  rw [Option.some.injEq,eq_comm]

theorem Valid.logical : Terminal (input v r) ↔ z=true :=
  (terminal v r h).trans g.2.symm

theorem Valid.physical :
    (∃t,First (install v r) true t) ↔ ∃i,Triple (Latch.initial P (input v r)) i := by
  rw [Valid.station h g,eq_comm,g.2,(emitter v r h).explicit]

theorem Valid.moving :
    (∃t,First (install v r) true t) ↔
      ∃i,(mount v r).bit i=true ∧ (mount v r).bit (i+10)=true ∧
        (mount v r).bit (i+20)=true := by
  rw [Valid.station h g,eq_comm,g.2,(mount v r).answer (emitter v r h)]

omit h g in
theorem eta_bound (p : Pair) (i : Nat) (z : Bool) :
    7+eta p (28+548*↑i) z<1300+2740*i := by
  have q : addr p z≤162 := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> cases z <;> decide
  have a := count p z
  let j : Int := 28+548*↑i+↑(addr p z)
  let n := (j-↑(Steer.Duet.lower (!z))).toNat
  let k : Fin (Steer.Duet.distance (!z)) :=
    ⟨n%Steer.Duet.distance (!z),Nat.mod_lt _ (by cases z <;> decide)⟩
  have e : Steer.Duet.date (!z) (n%Steer.Duet.distance (!z))<
      Steer.Duet.period (!z) := (Steer.Duet.arrivalTable (!z) k).1
  unfold eta flight
  unfold n j at e
  cases z <;> simp only [Bool.not_false,Bool.not_true,Steer.Duet.period,Steer.Duet.distance,
    Steer.Duet.lower,Bool.false_eq_true,if_false,if_true] at e ⊢ <;> omega

theorem Valid.early {t : Nat} (a : First (install v r) z t) (i : Nat) :
    t<(mount v r).tick i := by
  obtain ⟨k,l,p,w,f,c⟩ := (setup r h).locate g.1
  have y := (a.unique (w.report f)).2
  have u := eta_bound p k (andBit p)
  have e : 548*v.length+144<TrackUniform.stepSize P (input v r) i := by
    rw [TrackUniform.stepSize,TrackUniform.period]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [TrackTriplet.ticks]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have q := (TrackUniform.size (input v r)).1
    have o : 548*v.length+144≤(input v r).length := by
      rw [input,List.length_append,block_size];omega
    exact Nat.lt_trans (by omega)
      (Nat.lt_two_pow_self (n:=(TrackUniform.pack (input v r)).length+1))
  have := (mount v r).interval (emitter v r h) i
  omega

end Rule30.TrackChime.Answer
