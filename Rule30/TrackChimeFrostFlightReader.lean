import Rule30.TrackChimeFrostFlightSurvey

/-! Only a fixed tag table and a binary row are inputs to the reader.
The survey, depth comparisons, moving-band comparisons, and rule
choices are still external operations. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line cursor)

abbrev Choose := Row → Nat → Nat → Nat → Nat → Nat → Prop

inductive runWith (pick : Choose) (p : CTS.Program) (x : Row) : Nat → Nat → Nat → Nat → Prop
  | start {t} : survey x 0 0 t → runWith pick p x 0 0 t 0
  | step {i q t n b s m u v} :
      runWith pick p x i q t n → read x q n (some b) s →
      pick x s t n (Snap.pack (Snap.app p (cursor p i) (some b))) m →
      up x q 3 u → up x t (3*(Snap.app p (cursor p i) (some b)).length) v →
      runWith pick p x (i+1) u v m

def fires (pick : Choose) (p : CTS.Program) (x : Row) :=
  ∃i q t n,runWith pick p x i q t n ∧ flightTo x n t

variable (pick : Choose) (p : CTS.Program) (w : Word)

def Exact := ∀i,line p w i≠[] → ∀m,
  pick (seed w) (site p w i) (tail p w i) (tick p w i 0)
    (Snap.pack (send p w i)) m ↔ m=tick p w (i+1) 0

theorem bandExact : Exact linked p w := by
  intro i h m
  exact ⟨fun a => uniqueLink a (linkedAt p w i h),fun e => e.symm ▸ linkedAt p w i h⟩

def Ready (i : Nat) := runWith pick p (seed w) i (depth (3*i)) (tail p w i) (tick p w i 0)

theorem startsFrom : Ready pick p w 0 := by
  rw [Ready,Nat.mul_zero,base,immediate]
  exact .start ((initialTail _ _ _).mpr rfl)

theorem validRun (e : Exact pick p w) (i q t n : Nat) (a : runWith pick p (seed w) i q t n) :
    q=depth (3*i) ∧ t=tail p w i ∧ n=tick p w i 0 := by
  induction a with
  | start h =>
    rw [Nat.mul_zero,base,immediate]
    exact ⟨rfl,(initialTail _ _ _).mp h,rfl⟩
  | @step i q t n b s m u v h r z g k ih =>
    rcases ih with ⟨rfl,rfl,rfl⟩
    obtain ⟨l,y⟩ := (headAt _ _ _ _ _).mp r
    have d : line p w i≠[] := by intro a;rw [a] at l;contradiction
    rw [y,l] at z
    rw [l,tail] at k
    refine ⟨?_,?_,(e i d m).mp z⟩
    · rw [show 3*(i+1)=3*i+3 by omega];exact (staircase _ _ _ _).mp g
    rw [tail,advanceHeight _ _ _ d]
    exact (staircase _ _ _ _).mp k

theorem stepRun (e : Exact pick p w) (i : Nat) (g : Ready pick p w i) (d : line p w i≠[]) :
    Ready pick p w (i+1) := by
  obtain ⟨b,v,k⟩ := List.exists_cons_of_ne_nil d
  have h : send p w i=Snap.app p (cursor p i) (some b) := by rw [send,k];rfl
  refine runWith.step g ((headAt _ _ _ _ (some b)).mpr ⟨by rw [k];rfl,rfl⟩) ?_ ?_ ?_
  · rw [←h];exact (e i d _).mpr rfl
  · rw [staircase,show 3*(i+1)=3*i+3 by omega]
  rw [←h,tail,tail,advanceHeight _ _ _ d,staircase]

theorem exactReader (e : Exact pick p w) :
    fires pick p (seed w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,q,t,n,h,g⟩
    obtain ⟨_,b,c⟩ := validRun _ _ _ e i q t n h
    rw [b,c] at g
    exact ⟨i,(empty _ _ _ _ (fun _ => rfl)).mp g⟩
  rintro ⟨i,h⟩
  change line p w i=[] at h
  have a : ∃j,Ready pick p w j ∧ line p w j=[] := by
    have y (k : Nat) : Ready pick p w k ∨ ∃j,Ready pick p w j ∧ line p w j=[] := by
      induction k with
      | zero => exact .inl (startsFrom _ _ _)
      | succ k ih =>
        rcases ih with r|r
        · by_cases b : line p w k=[]
          · exact .inr ⟨k,r,b⟩
          exact .inl (stepRun _ _ _ e _ r b)
        exact .inr r
    exact (y i).elim (fun z => ⟨i,z,h⟩) id
  obtain ⟨j,g,v⟩ := a
  exact ⟨j,_,_,_,g,(empty _ _ _ _ (fun _ => rfl)).mpr v⟩

theorem correct :
    fires linked p (seed w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  exactReader _ _ _ (bandExact _ _)

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    fires linked Penta.Fixed.source (seed (Penta.Fixed.input q s)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (correct Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Flight
