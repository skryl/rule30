import Rule30.WatchHeadSieveInstall

/-! An unbounded sequence of nonempty unmarked appends. Each prefix
command takes sixteen ticks. The final singleton uses the four-tick
Queue. The alarm looks for one absolute word on every tick throughout.
This simulation is restricted to the given family of source tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Pulse (Word)

theorem drained :
    (clock false).Move 3 (Queue.data prog).length ((clock false).row 0) 3 ∧
    (clock false).State (CTS.next (CTS.initial prog [false])) 3 := by
  have p := ((clock false).move (table false) (n:=0) (j:=0)
    (b:=false) (w:=[]) rfl 3).mpr rfl
  exact ⟨p,(((clock false).transition (table false)
    ((clock false).start (p:=prog) (w:=[false]) rfl)).2 3 p).2⟩

private theorem remainder {x : Row} (h : ¬guarded.eventually x) (d : Nat) :
    ¬guarded.eventually (run x d) ∧ ∀ j<d, ¬guarded.fires (run x j) := by
  refine ⟨?_,fun _ _ g => h ⟨_,g⟩⟩
  rintro ⟨t,p⟩
  exact h ⟨d+t,by rw [run_add];exact p⟩

def simulation : Simulation (@CTS.next prog) goal.marked guarded where
  Rel c x := (∃ k b, c=state k b ∧ x=past k b) ∨
    (c=CTS.next (CTS.initial prog [true]) ∧ x=run (start [true]) 196) ∨
    (CTS.halted c ∧ ¬guarded.eventually x)
  finish := by
    rintro c x (⟨k,b,rfl,rfl⟩|⟨rfl,rfl⟩|⟨f,_⟩) v
    · cases k with
      | zero => exact False.elim ((noEarly 0 b 0 (by decide)) v)
      | succ k => exact False.elim ((moves _ _).1 v)
    · exact ⟨2840,by rw [←run_add];exact heard.1⟩
    have g := v.2
    rw [show c.tape=[] from f] at g
    contradiction
  advance := by
    rintro c x (⟨k,b,rfl,rfl⟩|⟨rfl,rfl⟩|⟨f,g⟩) v
    · cases k with
      | succ k =>
        refine ⟨16,by decide,.inl ⟨k,b,(moves _ _).2,?_⟩,?_⟩
        · exact remaining (u:=1) (show k+1=1+k by omega) b
        exact fun j l => silentBefore (k+1) b j (by omega)
      | zero =>
        cases b
        · obtain ⟨a,d⟩ := remainder silent 12
          exact ⟨12,by decide,.inr (.inr ⟨rfl,a⟩),d⟩
        exact ⟨196,by decide,.inr (.inl ⟨rfl,rfl⟩),fun j l => heard.2 _ (by omega)⟩
    · exact False.elim (v ⟨rfl,rfl⟩)
    obtain ⟨a,d⟩ := remainder g 1
    have e : CTS.next c=c := by rw [CTS.next,show c.tape=[] from f]
    exact ⟨1,by decide,.inr (.inr ⟨by rwa [e],a⟩),d⟩

theorem exact (n : Nat) (b : Bool) :
    guarded.eventually (code.row (tape n b)) ↔
    Halts CTS.next goal.marked (CTS.initial prog (tape n b)) :=
  (simulation.correct (.inl ⟨3*n,b,(ready n b).symm,installation n b⟩)).symm

theorem positive (n : Nat) : Report (code.row (tape n true)) (48*n+3036) := by
  refine ⟨by rw [run_add,atLaunch];exact heard.1,?_⟩
  intro t l
  by_cases u : t<48*n
  · rw [installation]
    exact silentBefore _ _ _ (by omega)
  rw [show t=48*n+(t-48*n) by omega,run_add,atLaunch]
  exact heard.2 _ (by omega)

theorem negative (n : Nat) : ¬guarded.eventually (code.row (tape n false)) := by
  rintro ⟨t,f⟩
  by_cases u : t<48*n
  · rw [installation] at f
    exact silentBefore _ _ _ (by omega) f
  rw [show t=48*n+(t-48*n) by omega,run_add,atLaunch] at f
  exact silent ⟨_,f⟩

theorem transmitted (n : Nat) :
    let x := run (code.row (tape n true)) (48*n+196)
    x 242=false ∧ ∀ b, guarded.eventually (trial x 242 b) ↔ b=false := by
  dsimp only
  rw [run_add,atLaunch]
  exact ⟨generated.2.2.2,send⟩

theorem unbounded (l : Nat) :
    ∃ w : Word, ∃ n t, l<n ∧ l<t ∧
      goal.marked (iterateSource CTS.next (CTS.initial prog w) n) ∧
      (∀ i<n, ¬goal.marked (iterateSource CTS.next (CTS.initial prog w) i)) ∧
      Report (code.row w) t := by
  exact ⟨tape l true,3*l+1,48*l+3036,by omega,by omega,
    made l,fun i h => noEarly _ _ _ (by omega),positive l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
