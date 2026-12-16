import Rule30.CopperGuardSentinelFlag

/-!
Authenticate a boundary by following the unique moving Move
durations on the physical orbit. The observation predicate uses
no source configurations. The unbounded moving reader still
does the authentication, so this is not a local fixed detector.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program halted)
open Pulse (Word)
open Queue.Binary (Move)
open Queue.Flare.Focus.Path (live state)

variable (p : Program) (w : Word)

def film (u : Nat) : Row :=
  fun z => Ruler.frame (seed p w) (whenAt p w u) (z-(socket p w).station)

def edge (u d : Nat) :=
  Move (carrier p w) (Queue.Fast.shape (socket p w).prog) (film p w u) d

inductive Visit : Nat → Nat → Prop where
  | start : Visit 0 0
  | step {j u d : Nat} : Visit j u → edge p w u d → Visit (j+1) (u+d)

def detects :=
  ∃ i u, Visit p w (key p w i) u ∧ report p w i u

theorem real (u : Nat) : film p w u=(carrier p w).row u := by
  funext i
  rw [film,seed,socket,GuardFork.physical]
  rfl

theorem trace (j : Nat) (e : live (socket p w).prog (input p w) j) :
    Visit p w j ((socket p w).strobe (input p w) j) := by
  induction j with
  | zero =>
    have h : (socket p w).strobe (input p w) 0=0 :=
      Nat.sub_self (Queue.Binary.age 0 (input p w))
    rw [h];exact .start
  | succ j ih =>
    obtain ⟨_,d,_,m,t,_⟩ := (socket p w).advance _ e
    rw [←t]
    refine .step (ih (fun k a => e k (by omega))) ?_
    rw [edge,real]
    exact (m d).mpr rfl

theorem authentic {j u : Nat} (h : Visit p w j u) :
    live (socket p w).prog (input p w) j ∧ u=(socket p w).strobe (input p w) j := by
  induction h with
  | start =>
    exact ⟨by intro i l;omega,(Nat.sub_self (Queue.Binary.age 0 (input p w))).symm⟩
  | @step j u d v m ih =>
    obtain ⟨a,rfl⟩ := ih
    rw [edge,real] at m
    have s := ((socket p w).genuine _ a).1
    have n := (Queue.Binary.transition _ ((socket p w).loaded _) s).1.mp ⟨_,m⟩
    have z : live (socket p w).prog (input p w) (j+1) := by
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
      · exact n
      exact a i g
    obtain ⟨_,k,_,r,t,_⟩ := (socket p w).advance _ z
    rw [(r d).mp m]
    exact ⟨z,t⟩

theorem command (i : Nat) (u : Nat) :
    Visit p w (key p w i) u ↔ live p w i ∧ u=strobe p w i := by
  constructor
  · intro a
    obtain ⟨e,d⟩ := authentic p w a
    refine ⟨?_,d⟩
    intro j l h
    have g : key p w j<key p w i := by unfold key GuardFork.inner;omega
    apply e _ g
    change (state (socket p w).prog (input p w) (key p w j)).tape=[]
    rw [content,show (state p w j).tape=[] from h]
    rfl
  rintro ⟨h,rfl⟩
  exact trace p w _ (reaches p w i h)

theorem firstEmpty (g : Halts CTS.next halted (CTS.initial p w)) :
    ∃ i, live p w i ∧ halted (state p w i) := by
  obtain ⟨i,e⟩ := g
  change halted (state p w i) at e
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : ∃ j<i, halted (state p w j)
    · obtain ⟨j,l,f⟩ := a
      exact ih j l f
    exact ⟨i,fun j l h => a ⟨j,l,h⟩,e⟩

theorem criterion : detects p w ↔ Halts CTS.next halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,u,a,r⟩
    obtain ⟨e,rfl⟩ := (command p w i u).mp a
    exact ⟨i,(atLaunch p w i e).mp r⟩
  intro g
  obtain ⟨i,e,h⟩ := firstEmpty p w g
  exact ⟨i,strobe p w i,(command p w _ _).mpr ⟨e,rfl⟩,(atLaunch p w i e).mpr h⟩

end Rule30.Copper.GuardSentinel
