import Rule30.WatchHeadCanalDock

/-! Each slot specifies the rightmost change at an actual dyadic
time and the negative detector pattern at the selected instant.
Changing any cells below that ray leaves the slot available. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Clock Top)
open Ruler (frame)

def Deck.slice (s : Deck) (d : Nat) := s.start >>> (s.gap-d)
structure Slot (s : Deck) (d j : Nat) : Prop where
  bound : d≤s.gap
  tap : Ray.walk (s.slice d) (2*2^j)=s.slice d ^^^ 1
  word : Ray.walk (s.slice d) d % 2^15=1495

def Tune (s : Deck) (u : Nat) (x : Row) (d : Nat) (b : Bool) :=
  x (-↑(u+d:Nat))=(s.base u (-↑(u+d:Nat)) ^^ b) ∧
  ∀ i> -↑(u+d:Nat), x i=s.base u i

variable {s : Deck} {u d j : Nat} {x : Row} {b : Bool}

theorem Slot.suffix (h : Slot s d j) (u : Nat) :
    Top (run (s.base u) u) (-↑d) (s.slice d) := by
  have e := (s.opening u).higher (s.gap-d)
  rw [show -↑s.gap+↑(s.gap-d:Nat)= -(↑d:Int) by have := h.bound;omega] at e
  exact e

theorem Slot.arrival (h : Slot s d j) (u : Nat) :
    Top (run (s.base u) (u+d)) 0 (Ray.walk (s.slice d) d) := by
  intro i
  have e := (h.suffix u).run d i
  rw [frame,←run_add,show -↑d+↑i+↑d=(0:Int)+↑i by omega] at e
  exact e

theorem Slot.pattern (h : Slot s d j) (u : Nat) (i : Fin 15) :
    run (s.base u) (u+d) (0+↑i.val)=(1495:Nat).testBit i.val := by
  rw [h.arrival,←h.word,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]

theorem Tune.after (p : Tune s u x d b) (t : Nat) :
    run x t (-↑(u+d:Nat)+↑t)=(run (s.base u) t (-↑(u+d:Nat)+↑t) ^^ b) ∧
    ∀ i> (-↑(u+d:Nat):Int)+↑t, run x t i=run (s.base u) t i := by
  cases b
  · have q : ∀ i≥ -↑(u+d:Nat), x i=s.base u i := by
      intro i hi
      by_cases e : i= -↑(u+d:Nat)
      · rw [e,p.1,Bool.xor_false]
      exact p.2 i (by omega)
    have g (k : Int) (l : -↑(u+d:Nat)+↑t≤k) : run x t k=run (s.base u) t k :=
      light_cone (fun i hi _ => q _ (by omega))
    rw [Bool.xor_false]
    exact ⟨g _ (Int.le_refl _),fun i l => g _ (by omega)⟩
  have e : Rightmost x (s.base u) (-↑(u+d:Nat)) := by
    refine ⟨?_,p.2⟩
    rw [p.1]
    cases s.base u (-↑(u+d:Nat)) <;> decide
  rw [Bool.xor_true]
  exact ⟨Bool.eq_not_of_ne (e.after t).1,(e.after t).2⟩

theorem Tune.before (p : Tune s u x d b) (t : Nat) (l : t<u+d) :
    ¬detector.fires (run x t) := by
  rw [matchesAt]
  intro e
  apply s.quiet u t
  rw [matchesAt]
  intro i
  exact ((p.after t).2 _ (by omega)).symm.trans (e i)

theorem Tune.literal (p : Tune s u x d b) (h : Slot s d j) :
    run x (u+d) 0=(!b) := by
  have e := (p.after (u+d)).1
  rw [show (-↑(u+d:Nat):Int)+↑(u+d:Nat)=0 by omega,
    show run (s.base u) (u+d) 0=true from (h.pattern u ⟨0,by decide⟩).trans (by decide +kernel)] at e
  rw [e,Bool.true_xor]

theorem Tune.gate (p : Tune s u x d b) (h : Slot s d j)
    (y : Row) (q : ∀ i>0, y i=run x (u+d) i) : detector.fires y ↔ y 0=false := by
  refine ⟨fun r => (necessary r).1.1,?_⟩
  intro r
  rw [matchesAt]
  intro i
  by_cases l : i.val=0
  · rw [l,Int.natCast_zero,Int.zero_add,r]
    decide +kernel
  rw [q _ (by omega),(p.after (u+d)).2 _ (by omega),h.pattern]
  exact (show ∀ k : Fin 15, k.val≠0 → (1495:Nat).testBit k.val=(1494:Nat).testBit k.val
    by decide +kernel) i l

theorem Tune.detect (p : Tune s u x d b) (h : Slot s d j) :
    detector.fires (run x (u+d)) ↔ b=true := by
  rw [p.gate h _ (fun _ _ => rfl),p.literal h]
  simp

theorem Tune.edit (p : Tune s u x d b) (h : Slot s d j) (v : Bool) :
    detector.fires (trial (run x (u+d)) 0 v) ↔ v=false := by
  rw [p.gate h _ (by intro i hi;rw [trial,if_neg (by omega)]),trial,if_pos rfl]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
