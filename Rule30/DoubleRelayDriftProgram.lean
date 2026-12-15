import Rule30.DoubleRelayDrift

/-!
The Y-zero exit switches from cancellation to transfer into Y.
The first residual unit and every other one thereafter cause an INC.
The stationary detector remains locked throughout this second loop.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift

inductive PC where
  | first | second | last | bump | odd | even | spin | halt
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .first => .decX .second .last
  | .second => .decY .first .bump
  | .last => .decY .halt .spin
  | .bump => .incY .odd
  | .odd => .decX .even .spin
  | .even => .decX .bump .spin
  | .spin => .decX .spin .spin
  | .halt => .halt

def start (r y : Nat) : Config PC := ⟨.first,r,y⟩
def branch (r y : Nat) : Config PC := ⟨if r=0 then .last else .second,r-1,y⟩
def test (r q : Nat) : Config PC :=
  ⟨if q=0 then .first else if turn q then .even else .odd,r,charge q⟩
def bump (r q : Nat) : Config PC := ⟨.bump,r,charge q⟩

theorem choose (r y : Nat) : Two.step program (start r y)=branch r y := by
  cases r <;> rfl

theorem chargeNext (q : Nat) (p : turn q=true) : charge (q+1)=charge q+1 := by
  simp [turn] at p
  unfold charge;omega

theorem chargeHold (q : Nat) (p : turn q=false) : charge (q+1)=charge q := by
  simp [turn] at p
  unfold charge;omega

theorem plus (r q : Nat) (p : turn q=true) :
    Two.step program (bump r q)=test r (q+1) := by
  rw [test,if_neg (by omega),flip,p,if_neg (by decide),chargeNext _ p]
  rfl

theorem take (r q : Nat) (ne : q≠0) (p : turn q=true) :
    Two.step program (test (r+1) q)=bump r q := by
  rw [test,if_neg ne,p,if_pos rfl]
  rfl

theorem skip (r q : Nat) (p : turn q=false) :
    Two.step program (test (r+1) q)=test r (q+1) := by
  have ne : q≠0 := by intro g;subst q;contradiction
  rw [test,test,if_neg ne,if_neg (show q+1≠0 by omega),flip,p,if_neg (by decide),if_pos (by decide),chargeHold _ p]
  rfl

theorem stop (q : Nat) (ne : q≠0) :
    Two.step program (test 0 q)=⟨.spin,0,charge q⟩ := by
  rw [test,if_neg ne]
  cases turn q <;> rfl

inductive Accepted : Config PC → Row → Prop
  | opening {x r y} (h : Split.Ready x r y) : Accepted (start r y) x
  | branch {x r y} (h : Split.Ready x r y) : Accepted (Drift.branch r y) (run x 1)
  | bump {x r q} (h : Flow x (r+1) q) (p : turn q=true) :
      Accepted (Drift.bump r q) (run x 2)
  | moving {x r q} (h : Flow x r q) (pos : q≠0) : Accepted (test r q) x
  | spin {x y} (h : Split.Locked x) : Accepted ⟨.spin,0,y⟩ x
  | halt {x y} (h : Split.Ready x 0 (y+1)) : Accepted ⟨.halt,0,y⟩ (run x 7)

theorem Flow.tested {x : Row} {r q : Nat} (h : Flow x r q) : Accepted (test r q) x := by
  cases q
  · exact .opening h.toZero
  exact .moving h (by omega)

def sim : Two.Realizes program Split.alarm where
  Rel := Accepted
  finish := by
    intro c x h done
    cases h with
    | halt g => exact ⟨0,(g.strict (by omega)).1⟩
    | @branch x r _ _ => cases r <;> contradiction
    | @moving x _ q _ ne =>
      rw [test,if_neg ne] at done
      cases e : turn q <;> rw [e] at done <;> contradiction
    | _ => contradiction
  advance := by
    intro c x h active
    cases h with
    | opening g =>
      refine ⟨1,by decide,?_,fun j hj => g.clear j (by omega)⟩
      rw [choose]
      exact .branch g
    | @branch x r y g =>
      cases r with
      | zero =>
        cases y with
        | zero =>
          refine ⟨12,by decide,?_,?_⟩
          · rw [←run_add]
            exact .spin g.lock
          intro j _
          rw [←run_add]
          exact fun f => g.never ⟨_,f⟩
        | succ y =>
          refine ⟨6,by decide,?_,?_⟩
          · rw [←run_add]
            exact .halt g
          intro j hj
          rw [←run_add]
          exact g.clear _ (by omega)
      | succ r =>
        cases y with
        | zero =>
          refine ⟨1,by decide,?_,?_⟩
          · rw [←run_add]
            exact .bump (fromZero g) rfl
          intro j _
          rw [←run_add]
          exact fun f => g.never ⟨_,f⟩
        | succ y =>
          refine ⟨511,by decide,?_,?_⟩
          · rw [←run_add]
            exact .opening g.step
          intro j hj
          rw [←run_add]
          exact g.silent _ (by omega) (by omega)
    | bump g p =>
      refine ⟨254,by decide,?_,?_⟩
      · rw [plus _ _ p,←run_add]
        exact g.next.tested
      intro j _
      rw [←run_add]
      exact fun f => g.safe ⟨_,f⟩
    | @moving x r q g ne =>
      cases r with
      | zero =>
        refine ⟨2,by decide,?_,fun j _ f => g.safe ⟨_,f⟩⟩
        rw [stop _ ne]
        cases q
        · contradiction
        exact .spin (g.lock.many _)
      | succ r =>
        cases p : turn q
        · refine ⟨256,by decide,?_,fun j _ f => g.safe ⟨_,f⟩⟩
          rw [skip _ _ p]
          exact g.next.tested
        refine ⟨2,by decide,?_,fun j _ f => g.safe ⟨_,f⟩⟩
        rw [take _ _ ne p]
        exact .bump g p
    | halt _ => exact False.elim (active rfl)
    | spin s =>
      refine ⟨1,by decide,.spin s.next,?_⟩
      exact fun j _ => (s.many _).quiet

theorem initial (r y : Nat) : sim.Rel (start r y) (Split.seed r y) :=
  Accepted.opening (Split.setup r y)

theorem correct (r y : Nat) :
    Halts (Two.step program) (stopped program) (start r y) ↔ r<y :=
  (sim.correct (initial r y)).trans (Split.compare _ _)

theorem liveTest (r y n : Nat) (ok : y+n≤r) :
    sim.Rel (test (r-y-n) n) (run (Split.seed r y) (512*y+span n)) :=
  (live r y n ok).tested

theorem liveBump (r y n : Nat) (ok : y+n<r) (p : turn n=true) :
    sim.Rel (bump (r-y-n-1) n) (run (Split.seed r y) (512*y+span n+2)) := by
  have g := live r y n (by omega)
  rw [show r-y-n=r-y-n-1+1 by omega] at g
  rw [run_add]
  exact Accepted.bump g p

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
