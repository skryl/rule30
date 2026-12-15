import Rule30.CompassBellApertureSevenSoundParityLayout

/-! All commands through the newly written head have unique
moving Queue durations. The input clock carries the extended
table, whose first possible changed step is the marked one. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal.Latch
open SparseTag (Bits)
open Flare
open Focus.Path (elapsed)

def start (v : Bits) (i : Nat) := Envelope.stamp period program v i

theorem positive : 0<period := by rw [pace];decide

namespace Final
variable {v : Bits} {b : Bool} (h : Final v b) {i : Nat}
include h

theorem moves (l : i≤visits v) :
    let c := clock v
    let s := state v i
    let a := elapsed program v i
    c.State s a ∧ c.parse (c.row a) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀d,c.RawMove (Fast.shape program) (c.row a) d ↔ d=u) ∧
      a+u=elapsed program v (i+1) ∧ c.State (CTS.next s) (a+u) :=
  Focus.Path.move (loaded v) (w:=v) rfl (fun j r => h.active (by omega))

theorem reports (l : i≤visits v) :
    (clock v).RawReport (Fast.shape program) 0 i 0 ↔ Parity.goal.marked (source v i) := by
  let c := clock v
  have g := (c.rawMarkedStep (p:=Envelope.target Parity.goal) (loaded v)
    (c.start (p:=program) (w:=v) rfl) i).symm
  change c.RawReport _ _ _ _ ↔ (Envelope.target Parity.goal).marked (state v i) at g
  rw [h.copy l] at g
  exact g

theorem answerAt : Parity.goal.marked (source v (visits v)) ↔ b=true := by
  rw [h.ends]
  exact ⟨fun g => Option.some.inj g.2,fun a => ⟨rfl,congrArg some a⟩⟩

theorem last (l : i≤visits v) (g : Parity.goal.marked (source v i)) :
    b=true ∧ i=visits v := by
  have e := Nat.le_antisymm l (Nat.le_of_not_lt fun f => h.before i f g)
  rw [e] at g
  exact ⟨h.answerAt.mp g,e⟩

theorem generated :
    let c := clock v
    let k := visits v
    let a := age v
    (∀i<k,¬c.RawReport (Fast.shape program) 0 i 0) ∧
    (c.RawReport (Fast.shape program) 0 k 0 ↔ b=true) ∧
    c.State (CTS.initial program [b]) a ∧ c.parse (c.row a) (3*k) [b]=true ∧
    (c.Mark 4 0 (c.row a) ↔ b=true) := by
  have r := h.moves (Nat.le_refl _)
  dsimp only at r
  rw [h.finished,h.clockAt] at r
  have e : (clock v).E+age v=Rotor.Front.Pair.Compass.Queue.launch (3*visits v) [b] := h.date
  refine ⟨fun j l g => h.before j l ((h.reports (Nat.le_of_lt l)).mp g),
    (h.reports (Nat.le_refl _)).trans h.answerAt,r.1,r.2.1,?_⟩
  have g := ((clock v).parsed e)
  constructor
  · rintro ⟨j,w,_,u⟩
    have z := (g _ _).mp u
    exact (List.cons.inj z.2).1.symm
  rintro rfl
  refine ⟨3*visits v,[],?_,r.2.1⟩
  have p := (Focus.Path.reaches (p:=program) (w:=v) (k:=visits v)
    (fun j l => h.active (by omega))).1
  change (state v (visits v)).phase=_ at p
  rw [h.finished] at p
  exact congrArg Fin.val p.symm

theorem rises (l : i≤visits v) : start v i<start v (i+1) := by
  obtain ⟨_,_,u,g,_,e,_⟩ := h.moves l
  rw [start,start,Envelope.stamp,Envelope.stamp,←e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) positive

theorem atEnd : start v (visits v)=time v := by
  rw [start,Envelope.stamp,h.clockAt];rfl

theorem early (l : i≤visits v) : start v i≤time v := by
  rw [←h.atEnd]
  rcases Nat.lt_or_eq_of_le l with a|rfl
  · exact Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left
      (Focus.Path.earlier (loaded v) (w:=v) rfl (fun j e => h.active (by omega)) a) positive)
  exact Nat.le_refl _

end Final
end Rule30.Watched.Control.Seven.Edge.Sound.Balance
