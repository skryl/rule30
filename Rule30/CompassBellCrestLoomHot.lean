import Rule30.CompassBellCrestLoomChange

/-!
Every pair and place can decide the actual first source mark,
in either direction. Each late report can be cancelled forever
by one diagnostic reset immediately beside the stationary detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open HiddenTile
open Difference (detector firstAt)

variable {w : Word} {u v : Data} {h i j : Nat} {d : Bool}

theorem flatBatch {xs : Data} (e : Equal xs) (h : Nat) : Flat (batch h xs) := by
  induction xs with
  | nil => exact fun _ l => by contradiction
  | cons p xs ih =>
    exact (cellFlat _ (e.tied p (by simp))).join (ih (fun a l => e a (by simp [l])))

theorem flatTrace {xs : Data} (e : Equal xs) (h n : Nat) : Flat (trace h xs n) := by
  induction h generalizing xs n with
  | zero => exact fun _ l => by contradiction
  | succ h ih => exact ((flatBatch e _).join (idleFlat _)).join (ih e.smaller _)

theorem flatScript {xs : Data} (e : Equal xs) (h : Nat) :
    Flat (script (seed h xs)) := by
  by_cases g : xs=[]
  · rw [g,empty];exact fun _ l => by contradiction
  rw [layout h g]
  exact (idleFlat _).join (flatTrace e _ _)

theorem tie (a : Equal u) (b : Equal v) :
    Equal (u++(0,0)::v) := by
  intro p l
  rcases List.mem_append.mp l with g|g
  · exact a _ g
  rcases List.mem_cons.mp g with rfl|g
  · rfl
  exact b _ g

def input (h : Nat) (u v : Data) (d : Bool) (j : Nat) :=
  seed h (u++spike d j::v)

def date (h : Nat) (u v : Data) (j : Nat) :=
  slot h (u.length+(v.length+1)) u.length j

def Reached (w : Word) (k : Nat) (d : Bool) :=
  ∃z, Holds ((d,!d)::z) (run (board w) (41069*k)) ∧ Flat z ∧
    (∀ t<41069*k,¬detector.fires (run (board w) t))

theorem atDate (a : Equal u) (b : Equal v) (l : j<h) (d : Bool) :
    Reached (input h u v d j) (date h u v j) d := by
  have e := (single d j).script l u v
  rw [different,List.length_append,List.length_cons] at e
  obtain ⟨x,y,f,g,c⟩ := e
  have r := flatScript (tie a b) h
  rw [f] at r
  have t := installed (input h u v d j)
  rw [input,g] at t
  obtain ⟨p,q⟩ := crossed t (fun z e => r z (by simp [e]))
  rw [c] at p q
  exact ⟨y,p,fun z e => r z (by simp [e]),q⟩

theorem Reached.hit (e : Reached w i d) : firstAt (board w) (whenAt i d) := by
  obtain ⟨z,t,_,p⟩ := e
  exact (Restart.resumeTime p).mpr ⟨_,rfl,pulse t⟩

theorem Reached.necessary (e : Reached w i true) :
    run (board w) (41069*i+24004) (-2)=true ∧
    ¬detector.eventually (Restart.reset (run (board w) (41069*i+24004))) := by
  obtain ⟨z,t,q,_⟩ := e
  rw [run_add]
  exact ⟨(reportBit t).1,off t q⟩

theorem live (a : Equal u) (b : Equal v) (l : j<h) (d : Bool) :
    First (input h u v d j) (8*date h u v j+5) ∧
      firstAt (board (input h u v d j)) (whenAt (date h u v j) d) := by
  have z := (atDate a b l d).hit
  exact ⟨(valid h _).first z,z⟩

theorem necessary (a : Equal u) (b : Equal v) (l : j<h) :
    run (board (input h u v true j)) (41069*date h u v j+24004) (-2)=true ∧
    ¬detector.eventually (Restart.reset
      (run (board (input h u v true j)) (41069*date h u v j+24004))) :=
  (atDate a b l true).necessary

theorem late (u v : Data) (l : j<h) : h+j<date h u v j := by
  unfold date slot
  have := positionLower l (u.length+(v.length+1)) 1 u.length (by decide)
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
