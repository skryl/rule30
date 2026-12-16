import Rule30.TrackQuorumCalendar

/-! The only data sites queried in a candidate block lie on one
moving ray. The high source marks the beginning and end of a valid
block. The remaining times read beyond the eastern edge. -/
namespace Rule30.TrackQuorum.Fast
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open TrackPairRead.Serial (proposal ready nilRay away)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def dates (p : CTS.Program) (z : Word) := (Phase.plan (panel p) (rank z)).map (day p z)

def ray (p : CTS.Program) (t : Nat) : Int :=
  let z := label t
  if ready p z then
    if t=first z ∨ t=last z then (panel p).source
    else if t∈dates p z then (panel p).tap (rank z+2)
    else nilRay p
  else nilRay p

def position (p : CTS.Program) (t : Nat) := ray p t+↑((panel p).P*t)

def signal (p : CTS.Program) (x : Row) (t : Nat) :=
  run x ((panel p).P*t) (position p t)

variable {p : CTS.Program} {z w : Word} {t i : Nat}

theorem count (p : CTS.Program) (z : Word) :
    (dates p z).length≤3*(proposal z).length+3 := by
  rw [dates,List.length_map]
  exact (Phase.limit (panel p) (rank z)).1

theorem actual (p : CTS.Program) (x : Row) (t : Nat) :
    signal p x t=(panel p).after x t (ray p t) := rfl

theorem marker (w : Word) (r : ready p z) (h : t=first z ∨ t=last z) :
    signal p ((Queue.code p).row w) t=true := by
  have a := (order z).1
  have e : label t=z := labelWithin (by omega) (by omega)
  rw [actual,ray]
  simp only [e,if_pos r,if_pos h,Queue.encoded,Queue.install,Queue.Panel.deck,
    (panel p).clock]
  exact (((panel p).blank 0 _).mp (((panel p).reset _ 0).mpr (by simp))).1

theorem same (p : CTS.Program) (z : Word) (i s : Nat) :
    let q := panel p
    q.after (q.stream s) (day p z i) (q.tap (rank z+2))=
      q.after (q.after (q.stream s) (waitTime p z)) i (q.tap (rank z+2)) := by
  dsimp only
  rw [(panel p).clock,(panel p).clock,(panel p).clock,Nat.add_assoc s (waitTime p z),
    Nat.add_comm s,Nat.add_comm s]
  change Phase.bit _ (rank z+2) (day p z i+s)=Phase.bit _ (rank z+2) (waitTime p z+i+s)
  have e : day p z i%Phase.cycle (rank z+2)=(waitTime p z+i)%Phase.cycle (rank z+2) :=
    phase p z i
  rw [Phase.reduce,Phase.reduce _ _ (waitTime p z+i),e]

theorem read (w : Word) (r : ready p z) (l : i∈Phase.plan (panel p) (rank z)) :
    signal p ((Queue.code p).row w) (day p z i)=
      (panel p).after ((panel p).after ((Queue.code p).row w) (waitTime p z)) i
        ((panel p).tap (rank z+2)) := by
  obtain ⟨a,b,_⟩ := dayBounds p z i
  have e := labelWithin (Nat.le_of_lt a) (Nat.le_of_lt b)
  have f : day p z i∈dates p z := List.mem_map.mpr ⟨i,l,rfl⟩
  have d : ¬(day p z i=first z ∨ day p z i=last z) := by omega
  rw [actual,ray]
  simp only [e,if_pos r,if_neg d,if_pos f,Queue.encoded,Queue.install,Queue.Panel.deck]
  exact same p z i _

theorem classify (g : signal p ((Queue.code p).row w) t=true) :
    ready p (label t) ∧
      (t=first (label t) ∨ t=last (label t) ∨ t∈dates p (label t)) := by
  rw [actual,ray] at g
  split at g
  · rename_i r
    refine ⟨r,?_⟩
    split at g
    · omega
    split at g
    · exact .inr (.inr (by assumption))
    rw [away] at g
    contradiction
  rw [away] at g
  contradiction

theorem middle (a : t∈dates p z) : first z<t ∧ t<last z ∧ t%3=1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  exact dayBounds p z i

end Rule30.TrackQuorum.Fast
