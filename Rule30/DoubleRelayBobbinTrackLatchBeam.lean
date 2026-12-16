import Rule30.DoubleRelayBobbinTrackLatchEmitter
import Rule30.DoubleRelayBobbinTrackQuietBeamRun

/-! At actual Quiet contacts, Latch's three positive command samples
become three trains of physical 0110 packets. In the latched orbit
the trains repeat at a geometric sequence of ages, each individual
train using a two-tick cadence. Detecting the right contacts is a
separate requirement. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Beam
open HiddenTile.Ivy.Fifo (Word line)
open Quiet (age position)
set_option Elab.async false

def row (v : Word) := Quiet.board (Weave.input v)
def offset (v : Word) := age 0 (Weave.input v)
def time (P v : Word) (r : Nat → Nat) :=
  Quiet.tick (source P) (Weave.input v).length (row v) r
def Out (P v : Word) (r : Nat → Nat) (n k : Nat) :=
  Quiet.Beam.Train (row v) (time P v r k) (position k (time P v r k)) n
def Three (P v : Word) (r : Nat → Nat) (n k : Nat) :=
  Out P v r n k ∧ Out P v r n (k+10) ∧ Out P v r n (k+20)

theorem out (P v : Word) (r : Nat → Nat) {n k : Nat} (b : 4*n+6≤k) :
    Out P v r n k ↔ read P v r k=true :=
  (Quiet.beam (source P) (Weave.input v) r k).train n (by omega)

theorem three (P v : Word) (r : Nat → Nat) {n k : Nat} (b : 4*n+6≤k) :
    Three P v r n k ↔ Alarm (read P v r) k := by
  rw [Three,out _ _ _ b,out _ _ _ (by omega),out _ _ _ (by omega)]
  rfl

theorem toggle (P v : Word) (r : Nat → Nat) {n k : Nat} (b : 4*n+6≤k) :
    let t := time P v r k
    let a := position k t
    Quiet.Beam.Train (Quiet.Beam.veto (row v) t a) 0 a n ↔ ¬Out P v r n k :=
  (Quiet.beam (source P) (Weave.input v) r k).causal n (by omega)

variable {P v : Word} {H : Prop}

theorem no_false (h : Emitter P v H) (r : Nat → Nat) {n k : Nat} (b : 4*n+6≤k)
    (e : Three P v r n k) : H :=
  h.explicit.mp ⟨k,(physical_alarm _ _ _ _).mp ((three _ _ _ b).mp e)⟩

theorem permanent (h : Emitter P v H) (n : Nat) :
    (∃j,4*n+6≤j ∧ ∀ (r : Nat → Nat) i,
      (Out P v r n (j+i) ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34) ∧
      (Three P v r n (j+i) ↔ i%40=0)) ↔ H := by
  constructor
  · rintro ⟨j,g,q⟩
    exact no_false h _ g ((q (fun _ => 0) 0).2.mpr rfl)
  intro e
  obtain ⟨j,q⟩ := h.arrival.mpr e
  let d := 40*(n+1)
  refine ⟨j+d,by unfold d;omega,fun r i => ?_⟩
  rw [out _ _ _ (by unfold d;omega),three _ _ _ (by unfold d;omega),Nat.add_assoc]
  have b := q r (d+i)
  rw [show (d+i)%40=i%40 by unfold d;omega] at b
  exact b

theorem date {k : Nat} (e : iterateSource CTS.next (initial P v) k=seed P) :
    offset v+time P v (fun _ => 0) k=6*2^k := by
  have z (j : Nat) : Quiet.delay (fun _ => 0) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Quiet.delay,ih]
  have d : line (source P) (Weave.input v) k=Weave.input [false] :=
    congrArg CTS.Config.tape e
  rw [offset,time,row,Quiet.tick,Quiet.restored,Quiet.late,z,Nat.mul_zero,Nat.add_zero,
    Quiet.date,←Nat.add_assoc,(Quiet.aligned _ _ _).1,d]
  change 2^k*5+2^k=6*2^k
  omega

/-- A launch on the actual late orbit, with no retries or intervention. -/
theorem radiate (h : Emitter P v H) (p : H) (n : Nat) :
    ∃j,4*n+6≤j ∧ ∀i : Nat,let k := j+40*i
      let t := time P v (fun _ => 0) k
      offset v+t=6*2^k ∧
      Quiet.Beam.Train (row v) t (position k t) (n+i) ∧
      Three P v (fun _ => 0) (n+i) k := by
  obtain ⟨j,f⟩ := h.stable p
  refine ⟨j+40*(n+1),by omega,fun i => ?_⟩
  let k := j+40*(n+1)+40*i
  have l : 4*(n+i)+6≤k := by unfold k;omega
  have q := f (n+1+i)
  rw [show j+40*(n+1+i)=k by unfold k;omega] at q
  have g := (three P v (fun _ => 0) l).mpr ((physical_alarm P v _ _).mpr q.2)
  exact ⟨date q.1,g.1,g⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Beam
