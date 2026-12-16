import Rule30.TrackChimeFrostFlightLevels

/-! Find the tail directly from raw packets. Starting at launch zero,
follow first passes with no append selection until the empty symbol.
This survey reads only the same orbit and is independent of the rule table. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)

def read (x : Row) (q n : Nat) (a : Option Bool) (s : Nat) :=
  breaks x n s ∧ up x q (Snap.depth a) s

theorem uniqueDepth (i j : Nat) (e : depth i=depth j) : i=j := by
  by_cases h : i<j
  · have := ordered _ _ h;omega
  by_cases h : j<i
  · have := ordered _ _ h;omega
  omega

theorem headAt (p : CTS.Program) (w : Word) (i s : Nat) (a : Option Bool) :
    read (seed w) (depth (3*i)) (tick p w i 0) a s ↔
      a=(line p w i).head? ∧ s=site p w i := by
  rw [read,brokenAt _ _ _ _ (fun _ => rfl),staircase]
  constructor
  · rintro ⟨e,l⟩
    have g := Nat.add_left_cancel (uniqueDepth _ _ (l.symm.trans e))
    have f : ∀x y : Option Bool,Snap.depth x=Snap.depth y → x=y := by
      intro x y
      rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide
    exact ⟨f _ _ g,e⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem uniquePass {x : Row} {s n a b : Nat} (p : firstPass x n s a) (q : firstPass x n s b) :
    a=b := uniqueVisit
  (show nextVisit x s n a from ⟨p.2.1,((sweep _ _ _).mp p.2.2.1).1,p.2.2.2⟩)
  ⟨q.2.1,((sweep _ _ _).mp q.2.2.1).1,q.2.2.2⟩

inductive survey (x : Row) : Nat → Nat → Nat → Prop
  | stop {q n} : read x q n none q → survey x q n q
  | more {q n s b m r t} : read x q n (some b) s → firstPass x n s m →
      up x q 3 r → survey x r m t → survey x q n t

def drain : CTS.Program := ⟨1,by decide,fun _ => []⟩

theorem noSend (w : Word) (i : Nat) : send drain w i=[] := by
  simp [send,Snap.app,drain]

theorem drop (w : Word) (i : Nat) (h : line drain w i≠[]) :
    (line drain w (i+1)).length<(line drain w i).length := by
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [HiddenTile.Ivy.Fifo.tick,e]
  cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne,HiddenTile.Ivy.Fifo.table,drain]

theorem unchanged (w : Word) (i : Nat) (h : line drain w i≠[]) :
    tail drain w (i+1)=tail drain w i := by
  simp [tail,advanceHeight _ _ _ h,noSend]

theorem pass (w : Word) (i : Nat) (g : line drain w i≠[]) :
    firstPass (seed w) (tick drain w i 0) (site drain w i) (tick drain w (i+1) 0) := by
  have h := (regenerate _ _ _ g).1
  rw [noSend] at h
  exact h

theorem locate (w : Word) (i t : Nat) :
    survey (seed w) (depth (3*i)) (tick drain w i 0) t ↔ t=tail drain w i := by
  constructor
  · intro a
    cases a with
    | stop e =>
      have y := (headAt _ _ _ _ _).mp e
      have z : line drain w i=[] := by cases h : line drain w i <;> simp [h] at y ⊢
      simp [tail,height,z]
    | more e a b f =>
      obtain ⟨v,h⟩ := (headAt _ _ _ _ _).mp e
      have z : line drain w i≠[] := by intro g;rw [g] at v;contradiction
      rw [h] at a
      rw [uniquePass a (pass w i z),(staircase _ _ _ _).mp b,
        show 3*i+3=3*(i+1) by omega] at f
      exact ((locate w (i+1) _).mp f).trans (unchanged _ _ z)
  rintro rfl
  by_cases z : line drain w i=[]
  · have h : tail drain w i=depth (3*i) := by simp [tail,height,z]
    rw [h]
    exact .stop ((headAt _ _ _ _ _).mpr (by simp [site,order,z,Snap.depth]))
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil z
  exact .more ((headAt _ _ _ _ (some b)).mpr ⟨by rw [e];rfl,rfl⟩) (pass _ _ z)
    ((staircase _ _ _ _).mpr (congrArg depth (show 3*(i+1)=3*i+3 by omega)))
    ((locate w (i+1) _).mpr (unchanged _ _ z).symm)
termination_by (line drain w i).length
decreasing_by all_goals exact drop _ _ z

theorem initialTail (p : CTS.Program) (w : Word) (t : Nat) :
    survey (seed w) 0 0 t ↔ t=tail p w 0 := by
  have h := locate w 0 t
  rw [Nat.mul_zero,base,immediate] at h
  exact h

end Rule30.TrackChime.Frost.Flight
