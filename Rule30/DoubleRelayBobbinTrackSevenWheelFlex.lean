import Rule30.DoubleRelayBobbinTrackSevenWheelReturn

/-! Arbitrary finite budgets and requested phases at every command. Losing complete high windows is safe with one representative per run of the same role. The sender itself is still an external hypothesis. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word)


variable (P v : Word) (N : Nat → Nat)
    (wants : ∀i,Fin (N i) → Int) (keep : ∀i,Fin (N i) → Prop)

def use (i k : Nat) := ∃j,keep i j ∧ East.Flex.retry P v N wants i j=k

theorem possible : Safe (use P v N wants keep) := by
  constructor
  · rintro i _ ⟨j,_,rfl⟩
    exact East.Flex.positive P v N wants i j
  rintro i l _ _ a ⟨j,_,rfl⟩ ⟨k,_,rfl⟩
  exact East.Flex.scale P v N wants a j k

def activeHead (i : Nat) :=
  Duo.samples P v true i=true ∧
  ∀t,adjacent (Duo.pulses P v true 0) t (East.tick P v i) →
    ¬alike 4 0 t (East.tick P v i)

def protects := ∀i,activeHead P v i → ∃j,keep i j

theorem reaches (g : protects P v N keep) :
    cover 4 0 (Duo.pulses P v true 0) (kept P v (use P v N wants keep)) := by
  apply starts
  intro t e first
  obtain ⟨i,z,rfl⟩ := (origin ..).mp e
  obtain ⟨j,u⟩ := g i ⟨z,first⟩
  exact ⟨i,z,rfl,_,j,u,rfl⟩

variable {P v N wants keep} {x : Row} {H : Prop} {c : Nat}

/-- Any choice of a Flare phase for any copy. Both the raw bit and
the listening phase are independent of that choice. -/
theorem authentic (t : Duo.Tuned P) (v : Word) (N : Nat → Nat)
    (wants : ∀i,Fin (N i) → Int) (i : Nat) (j : Fin (N i)) :
    let k := East.Flex.retry P v N wants i j
    East.flare P v i k=(wants i j)%143 ∧
    0<East.site P v i k ∧
    (genuine P v i k ↔ Duo.samples P v true i=true) ∧
    arrive P v c i k%7=East.tick P v i%7 := by
  exact ⟨East.Flex.phase t v N wants i j,
    East.position P v i (East.Flex.positive P v N wants i j),
    by rw [genuine,East.copy],labeled ..⟩

theorem delivered (t : Duo.Tuned P) (h : Emitter P v H) (safe : ¬H → Edge.Last P v)
    (g : protects P v N keep) (a : Armed (receiver true) x)
    (e : Supplies x (heard P v (use P v N wants keep) c)) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) :=
  observed t h safe (possible ..) (reaches P v N wants keep g) a e dense

variable {n : Nat} (m : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

def traffic (m : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))
    (N : Nat → Nat) (wants : ∀i,Fin (N i) → Int) (keep : ∀i,Fin (N i) → Prop)
    (c : Nat) :=
  let P := Edge.Script.P
  let v := Edge.Script.word m z
  heard P v (use P v N wants keep) c

theorem robust (g : protects Edge.Script.P (Edge.Script.word m z) N keep)
    (a : Armed (receiver true) x)
    (e : Supplies x (traffic m z N wants keep c)) (dense : Bool) :
    ((∃j,test count dense x j) ↔ Halts (Two.step m) (Two.stopped m) z) ∧
    ((∃j,∀u,j≤u → test count dense x (1048576*u+15679)) ↔
      Halts (Two.step m) (Two.stopped m) z) :=
  delivered Edge.Script.tuned (Edge.Script.correct m z) (Edge.Script.last m z) g a e dense

/-- One surviving copy at each high is sufficient, including at the
physical delay per site verified for an individual Courier flight. -/
theorem many (g : ∀i,Duo.samples Edge.Script.P (Edge.Script.word m z) true i=true → ∃j,keep i j)
    (a : Armed (receiver true) x)
    (e : Supplies x (traffic m z N wants keep 10)) (dense : Bool) :
    (∃j,test count dense x j) ↔ Halts (Two.step m) (Two.stopped m) z :=
  (robust m z (fun i h => g i h.1) a e dense).1

end Rule30.TrackChime.Seven.Wheel
