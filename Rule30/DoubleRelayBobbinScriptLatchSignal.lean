import Rule30.DoubleRelayBobbinScriptLatchAdvance

/-! No live infinite control produces even one hit, including inside incomplete sweeps. Reaching the stopping instruction produces unboundedly many distinct hit increments. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {Q : Type} {p : Program Q} {w : List (Cell Q)}

open Track (Alphabet)
variable (a : Alphabet (Cell Q)) {u : Word}

def Accumulates (h : Nat) {q : CTS.Program} (x : CTS.Config q) (m : Reader) :=
  ∀n : Nat,∃t,n≤(watch h x m t).2.hits

theorem quiet (g : Good p w) (r : a.Represents (controller p) w u)
    (l : ¬Halts (Track.step (controller p)) (Done p) w)
    (b : Bool) (f : b=true → long p w≠true) (k : Nat) :
    (watch a.h (sourceAt (a.program (controller p)) u) (false,⟨0,b,0⟩) k).2.hits=0 := by
  induction k using Nat.strongRecOn generalizing w u b with
  | ind k ih =>
    obtain ⟨j,v,h,s,t,d⟩ := progress a g r
    have y := d b 0
    have m : (b && long p w)=false := by
      cases b
      · rfl
      simp [f rfl]
    rw [scored,m] at y
    by_cases e : k<j
    · let x := sourceAt (a.program (controller p)) u
      let z : Reader := (false,⟨0,b,0⟩)
      have a0 := (finite a.h x z k (by simp [z])).1
      have a1 := (finite a.h (iterateSource CTS.next x k) _ (j-k) a0).2
      rw [←watch_add,Nat.add_sub_of_le (by omega : k≤j),y] at a1
      exact Nat.eq_zero_of_le_zero a1
    have no : ¬Halts (Track.step (controller p)) (Done p)
        (Track.step (controller p) w) := by
      rintro ⟨n,o⟩;exact l ⟨n+1,o⟩
    have guard : long p w=true → long p (Track.step (controller p) w)≠true :=
      fun i z => no ⟨0,adjacent g i z⟩
    rw [show k=j+(k-j) by omega,watch_add,t,y]
    exact ih (k-j) (by omega) (next g) s no _ guard

theorem ring (g : Good p w) (r : a.Represents (controller p) w u) (e : Done p w)
    (k n : Nat) :
    ∃t, (watch a.h (sourceAt (a.program (controller p)) u)
      (false,⟨0,true,k⟩) t).2.hits=k+n := by
  induction n generalizing u k with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨j,v,_,s,t,d⟩ := progress a g r
    rw [(latched g e).2] at s
    have y := d true k
    rw [(latched g e).1] at y
    obtain ⟨i,b⟩ := ih s (k+1)
    refine ⟨j+i,?_⟩
    rw [watch_add,t,y,show k+(n+1)=k+1+n by omega]
    exact b

theorem sound (g : Good p w) (r : a.Represents (controller p) w u)
    (e : Halts (Track.step (controller p)) (Done p) w) (b : Bool) (k : Nat) :
    Accumulates a.h (sourceAt (a.program (controller p)) u) (false,⟨0,b,k⟩) := by
  obtain ⟨n,o⟩ := e
  induction n generalizing w u b k with
  | zero =>
    obtain ⟨j,v,_,s,t,d⟩ := progress a g r
    have e : Done p w := o
    rw [(latched g e).2] at s
    have y := d b k
    rw [(latched g e).1,scored] at y
    intro m
    obtain ⟨i,a0⟩ := ring a g s e (k+if b && true then 1 else 0) m
    refine ⟨j+i,?_⟩
    rw [watch_add,t,y,a0]
    omega
  | succ n ih =>
    obtain ⟨j,v,_,s,t,d⟩ := progress a g r
    intro m
    obtain ⟨i,a0⟩ := ih (next g) s _ (k+if b && long p w then 1 else 0) o m
    refine ⟨j+i,?_⟩
    rw [watch_add,t,d]
    exact a0

theorem detects (g : Good p w) (r : a.Represents (controller p) w u) :
    let x := sourceAt (a.program (controller p)) u
    ((∃t,0<(watch a.h x init t).2.hits) ↔ Halts (Track.step (Deck.controller p)) (·=[]) w) ∧
    (Accumulates a.h x init ↔ Halts (Track.step (Deck.controller p)) (·=[]) w) := by
  dsimp only
  rw [←reached g]
  have hit : (∃t,0<(watch a.h (sourceAt (a.program (controller p)) u) init t).2.hits) →
      Halts (Track.step (controller p)) (Done p) w := by
    rintro ⟨t,o⟩
    apply Classical.byContradiction
    intro z
    exact (Nat.ne_of_gt o) (quiet a g r z false (by simp) t)
  exact ⟨⟨hit,fun h => sound a g r h false 0 1⟩,
    ⟨fun h => hit (h 1),fun h => sound a g r h false 0⟩⟩

end Rule30.DoubleRelay.Bobbin.Script.Latch
