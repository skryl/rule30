import Rule30.CopperChantTime

/-! The other run is still in its first command at contact. It never emits a triple or a station report. A one-site change at the selected high exchanges the full physical continuation. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat)

theorem busy : (rig P n).tick < (rig P n).time (extra n) 1 := by
  let w := (extra n).tail
  have a : extra n=true::w := rfl
  have e : (extra n).length=w.length+1 := congrArg List.length a
  have v : 2^(K n)=2^(w.length+1) := by rw [←e,long]
  have h : (rig P n).strobe (extra n) 1=Queue.Binary.cost (program P) 0 true w := by
    have z : state (program P) (extra n) 1=CTS.next
        (CTS.initial (program P) (true::w)) := rfl
    change Queue.Binary.elapsed (program P) (extra n) 1=_
    rw [Queue.Binary.elapsed,z,a]
    change age 1 (w++Queue.Binary.emit (program P) 0 true)-age 0 (true::w)=_
    rw [←(Queue.Binary.crossed (program P) 0 true w).2,Nat.add_sub_cancel_left]
  rw [Socket.tick,Socket.time,h]
  refine Nat.mul_lt_mul_of_pos_left ?_ (show 0<(rig P n).period from Nat.two_pow_pos _)
  change delta n<_
  have f : Queue.Binary.emit (program P) 0 true=
      [false,false,true,false,false,false,false,false,false,false,false,false] := by
    have k : Queue.phase (program P) (3*0)=⟨0,by change 0<8;decide⟩ := by
      apply Fin.ext
      simp [Queue.phase]
    rw [Queue.Binary.emit,Queue.production,if_pos rfl,k]
    rfl
  have c : body (Queue.Binary.emit (program P) 0 true)=4099 := by rw [f];decide
  rw [Queue.Binary.cost,c,
    show 0+1+w.length=w.length+1 by omega,←v]
  unfold delta lengthAt
  have l := abundant n
  unfold lengthAt at l
  omega

def row (b : Bool) := board (rig P n) (tape n b)

theorem selected : run (row P n true) (rig P n).tick (port (rig P n))=true := by
  have v := literal (rig P n) seedTape (Nat.le_refl (K n)) (liveAll P n true _)
  change (current P n true (K n)).tape.head?=some (raw (rig P n) seedTape (K n)) at v
  have g : atSite (rig P n) seedTape (K n)=port (rig P n) := site _ _ (begins P n)
  rw [center,List.head?_cons,raw,g,begins] at v
  exact (Option.some.inj v).symm

theorem switch :
    Copper.flip (run (row P n true) (rig P n).tick) (port (rig P n))=
      run (row P n false) (rig P n).tick :=
  exchange (rig P n) seedTape (v:=extra n) (gap n)

theorem blocked : run (row P n false) (rig P n).tick (port (rig P n))=false := by
  rw [←switch,Copper.flip,if_pos rfl,selected];rfl

theorem heard : Watched.Control.First (row P n true) (due (rig P n)) :=
  first (rig P n) seedTape (selected P n)

theorem never (t : Nat) : ¬Watched.alarm.fires (run (row P n false) t) :=
  silent (rig P n) (extra n) (blocked P n) t

theorem criterion (b : Bool) :
    Watched.alarm.eventually (row P n b) ↔ ∃j,Track.Triple (root P n b) j := by
  rw [flag]
  cases b
  · exact iff_of_false (fun ⟨t,h⟩ => never P n t h) (by decide)
  exact iff_of_true ⟨_,(heard P n).1⟩ rfl

end Rule30.Copper.Chant
