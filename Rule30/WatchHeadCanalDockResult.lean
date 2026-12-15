import Rule30.WatchHeadCanalDockEdit
import Rule30.WatchHeadCanalDockThird

/-! One more moving tap. The old suffix is preserved exactly.
These two concrete certificates cover two and three consecutive
phase-one trials, with any number of trailing zero symbols. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)
open Age.Writes (prog goal)

variable {s r : Deck} {m d j : Nat}

def Extends (s r : Deck) := s.gap≤r.gap ∧ r.start >>> (r.gap-s.gap)=s.start

theorem Extends.slice (h : Extends s r) (l : d≤s.gap) : r.slice d=s.slice d := by
  have := h.1
  rw [Deck.slice,Deck.slice,←h.2,←Nat.shiftRight_add,show r.gap-s.gap+(s.gap-d)=r.gap-d by omega]

theorem Extends.preserve (h : Extends s r) (p : Slot s d j) : Slot r d j :=
  ⟨Nat.le_trans p.bound h.1,by rw [h.slice p.bound,p.tap],by rw [h.slice p.bound,p.word]⟩

theorem Covered.extend (p : Covered s m) (h : Extends s r)
    (next : Slot r (offset m) (address m)) : Covered r (m+1) := by
  intro i l
  by_cases e : i=m
  · subst i;exact next
  exact h.preserve (p i (by omega))

theorem Covered.fewer (p : Covered s m) (l : j≤m) : Covered s j :=
  fun i q => p i (by omega)

theorem Two.covered : Covered Two.deck 2 := by
  intro i l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact Two.first
  exact Two.second

theorem Three.added : Extends Two.deck Three.deck :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem Three.covered : Covered Three.deck 3 :=
  Two.covered.extend Three.added Three.third

def Works (s : Deck) (n : Nat) (w : Word) :=
  (detector.eventually ((s.code n).row (input n w)) ↔ Halts CTS.next goal.marked (source n w)) ∧
  (detector.eventually ((s.code n).row (input n w)) ↔ ∃ i,
    (s.sender n w).RawReport (Fast.shape prog) 1 i 0) ∧
  (∀ j, j<w.length → Grid.ready w j → Inspection s n w j) ∧
  (∀ j, Grid.First w j → detector.fires (run (s.board n w) (time n w.length+offset j))) ∧
  (true∉w → ∀ t, ¬detector.fires (run (s.board n w) t))

theorem Covered.works (k : Covered s m) (n : Nat) (w : Word) (l : w.length≤m) :
    Works s n w := by
  have q := k.fewer l
  refine ⟨sourceAlarm n q,movingAlarm n q,fun j z e => inspect n q e z,?_,?_⟩
  · intro j h
    have g := (first n q h).2.2
    change detector.fires (run (s.board n w) (2*strobe n w.length j)) at g
    rwa [aligned] at g
  intro h t
  rw [s.same n w h]
  exact s.quiet _ _

theorem Two.reads (n : Nat) (a b : Bool) : Works Two.deck n [a,b] :=
  Two.covered.works n _ (Nat.le_refl _)

theorem Three.reads (n : Nat) (a b c : Bool) : Works Three.deck n [a,b,c] :=
  Three.covered.works n _ (Nat.le_refl _)

theorem Three.last (n : Nat) (b : Bool) :
    let w := [false,false,b]
    let x := Three.deck.sender n w
    let t := time n 3+28080
    let u := strobe n 3 2
    Age.Run prog x 0 5 u ∧ x.tap 16+↑t=0 ∧ x.row u (x.tap 16)=(!b) ∧
    (∀ i<t, ¬detector.fires (run x.x i)) ∧
    (x.Mark 2 1 (x.row u) ↔ b=true) ∧
    (detector.fires (run x.x t) ↔ b=true) := by
  intro w x t u
  have h : Grid.ready w 2 := by
    intro i g
    by_cases e : i<2
    · have p := g.hit.1
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [w] at p
    omega
  have l : 2<w.length := by simp [w]
  have q : x.P*u=t := aligned n 3 2
  obtain ⟨_,_,p,_,_,_,_,_,_,r,v,y,f,g,_⟩ := inspect n (w:=w) Three.covered h l
  rw [←q]
  exact ⟨p,r,v,y,f,g.trans f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
