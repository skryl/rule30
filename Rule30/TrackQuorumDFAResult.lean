import Rule30.TrackQuorumDFAStream
import Rule30.TrackQuorumResult
import Rule30.TrackQuorumPursuitQuiet
import Rule30.TrackQuorumCM

/-! On either unshifted universal compiler, every detector having at
most four waiting states produces a constant eventual decision from
the stream at site zero. No restriction on the number of dead or
reporting states is needed. -/
namespace Rule30.TrackQuorum.DFA
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def column (x : Row) (t : Nat) := run x t 0

def Shared (x : Row) := ∀t : Nat,t<11385 → column x t=run Header.reference (t+1) 1

theorem shared (P w : Word) (h : 11400≤Header.width P) :
    Shared ((Queue.code (Track.Shape.table P)).row w) := by
  intro t l
  exact Header.common P w t 0 (by omega) (by omega)

theorem ordinary (w : Word) : Shared (Track.Fixed.encoding.row w) :=
  shared Track.Fixed.P w (Nat.le_trans (by decide) Header.fixedSize)

theorem doubled {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    Shared (Track.Twin.Fixed.row p s) :=
  shared Track.Twin.Fixed.P _ (Nat.le_trans (by decide) Pursuit.room)

theorem rich {x : Row} (a : Shared x) (w : List Bool) (l : w.length≤10) :
    Seen 11385 (column x) w := by
  obtain ⟨t,b,c⟩ := verticalTen [] (fun i => w[i]?.getD false)
  refine ⟨t,by omega,fun i h => ?_⟩
  rw [a _ (by omega),←ordinary [] _ (by omega),column,c i (by omega),
    List.getElem?_eq_getElem h]
  rfl

variable {α : Type} {M : Reader α} {pool : List α} {x y : Row}

theorem constantDecision (cap : Covers M pool) (bound : pool.length≤4)
    (a : Shared x) (b : Shared y) (q : α) :
    Accept M q (column x) ↔ Accept M q (column y) :=
  identical cap bound (T:=11385) (fun t h => (a t h).trans (b t h).symm)
    (fun w l => rich a w (Nat.le_trans l (by decide))) q

theorem noDistinction (cap : Covers M pool) (bound : pool.length≤4)
    (f : Two.CM.Table → Two.CM.State → Row) (h : ∀p s,Shared (f p s)) (q : α) :
    ¬∀p s,Accept M q (column (f p s)) ↔ Two.CM.Terminates p s := by
  intro c
  let p := Two.CM.example3
  have d := constantDecision cap bound (h p ⟨0,1,0⟩) (h p ⟨0,0,0⟩) q
  rw [c,c,Two.CM.example3_result,Two.CM.example3_result] at d
  omega

theorem noFixed (cap : Covers M pool) (bound : pool.length≤4) (q : α) :
    ¬∀p s,Accept M q (column (Track.Fixed.encoding.row
      (Track.Fixed.input (Two.CM.program p) (Two.CM.start p s)))) ↔ Two.CM.Terminates p s :=
  noDistinction cap bound _ (fun _ _ => ordinary _) q

theorem noTwin (cap : Covers M pool) (bound : pool.length≤4) (q : α) :
    ¬∀p s,Accept M q (column (Track.Twin.Fixed.row
      (Two.CM.program p) (Two.CM.start p s))) ↔ Two.CM.Terminates p s :=
  noDistinction cap bound _ (fun _ _ => doubled _ _) q

end Rule30.TrackQuorum.DFA
