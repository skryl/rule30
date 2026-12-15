import Rule30.DoubleRelaySplitAlarm

/-!
An ordinary two-counter program on independent natural inputs. The
second instruction is reached after a single physical tick. Both
ways into the infinite loop wait for the absorbing half-line.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
abbrev PC := Balance.PC
abbrev start := Balance.start

def program : PC → Instr PC
  | .first => .decX .second .last
  | .second => .decY .first .spin
  | .last => .decY .halt .spin
  | .spin => .decY .spin .spin
  | .halt => .halt

def exit (r y : Nat) : Config PC := ⟨if r=0 then .last else .second,r-1,y⟩

theorem choose (r y : Nat) : Two.step program (start r y)=exit r y := by
  cases r <;> rfl

inductive Accepted : Config PC → Row → Prop
  | opening {x r y} (h : Ready x r y) : Accepted (start r y) x
  | branch {x r y} (h : Ready x r y) : Accepted (exit r y) (run x 1)
  | spin {x r} (h : Locked x) : Accepted ⟨.spin,r,0⟩ x
  | halt {x y} (h : Ready x 0 (y+1)) : Accepted ⟨.halt,0,y⟩ (run x 7)

theorem Ready.clear {x : Row} {r y : Nat} (h : Ready x r y) (t : Nat) (lt : t<7) :
    ¬alarm.fires (run x t) := by
  by_cases l : r<y
  · exact (h.strict l).2 _ (by omega)
  exact fun f => l (h.iff.mp ⟨_,f⟩)

def sim : Two.Realizes program alarm where
  Rel := Accepted
  finish := by
    intro c x h done
    cases h with
    | halt g => exact ⟨0,(g.strict (by omega)).1⟩
    | @branch x r _ _ => cases r <;> contradiction
    | _ => contradiction
  advance := by
    intro c x h active
    cases h with
    | opening g =>
      refine ⟨1,by decide,?_,fun j hj => g.clear j (by omega)⟩
      rw [choose]
      exact .branch g
    | @branch x r y g =>
      cases y with
      | zero =>
        refine ⟨12,by decide,?_,?_⟩
        · rw [←run_add]
          cases r <;> exact .spin g.lock
        intro j hj
        rw [←run_add]
        exact g.early _ (by omega)
      | succ y =>
        cases r with
        | zero =>
          refine ⟨6,by decide,?_,?_⟩
          · rw [←run_add]
            exact .halt g
          intro j hj
          rw [←run_add]
          exact g.clear _ (by omega)
        | succ r =>
          refine ⟨511,by decide,?_,?_⟩
          · rw [←run_add]
            exact .opening g.step
          intro j hj
          rw [←run_add]
          exact g.silent _ (by omega) (by omega)
    | halt _ => exact False.elim (active rfl)
    | spin s =>
      refine ⟨1,by decide,.spin s.next,?_⟩
      exact fun j _ => (s.many _).quiet

theorem initial (r y : Nat) : sim.Rel (start r y) (seed r y) :=
  Accepted.opening (setup r y)

theorem running (r y i : Nat) (a : i≤r) (b : i≤y) :
    sim.Rel (start (r-i) (y-i)) (run (seed r y) (512*i)) ∧
    sim.Rel (exit (r-i) (y-i)) (run (seed r y) (512*i+1)) := by
  rw [run_add]
  exact ⟨Accepted.opening (live _ _ _ a b),Accepted.branch (live _ _ _ a b)⟩

theorem correct (r y : Nat) :
    Halts (Two.step program) (stopped program) (start r y) ↔ r<y :=
  (sim.correct (initial r y)).trans (compare _ _)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
