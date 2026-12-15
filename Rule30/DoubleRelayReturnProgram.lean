import Rule30.DoubleRelayReturnMotion

/-!
Ordinary cancellation, transfer of alternate residual units, then
a third DECJZ loop consuming the resulting Y. Both the shorter and
the longer arm halt exactly on their first stationary report.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Drift (charge)

inductive PC where
  | first | second | last | bump | odd | even | drain | halt
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .first => .decX .second .last
  | .second => .decY .first .bump
  | .last => .decY .halt .halt
  | .bump => .incY .odd
  | .odd => .decX .even .drain
  | .even => .decX .bump .drain
  | .drain => .decY .drain .halt
  | .halt => .halt

def start (r y : Nat) : Config PC := ⟨.first,r,y⟩
def branch (r y : Nat) : Config PC := ⟨if r=0 then .last else .second,r-1,y⟩
def test (r q c : Nat) : Config PC :=
  ⟨if Drift.turn q then .even else .odd,r,charge q+c⟩
def bump (r q c : Nat) : Config PC := ⟨.bump,r,charge q+c⟩
def drain (y : Nat) : Config PC := ⟨.drain,0,y⟩

theorem choose (r y : Nat) : Two.step program (start r y)=branch r y := by
  cases r <;> rfl

theorem plus (r q c : Nat) (p : Drift.turn q=true) :
    Two.step program (bump r q c)=test r (q+1) c := by
  rw [test,Drift.flip,p,if_neg (by decide),Drift.chargeNext _ p,Nat.add_right_comm]
  rfl

theorem take (r q c : Nat) (p : Drift.turn q=true) :
    Two.step program (test (r+1) q c)=bump r q c := by
  rw [test,p,if_pos rfl];rfl

theorem skip (r q c : Nat) (p : Drift.turn q=false) :
    Two.step program (test (r+1) q c)=test r (q+1) c := by
  rw [test,test,Drift.flip,p,if_neg (by decide),if_pos (by decide),Drift.chargeHold _ p]
  rfl

theorem release (q c : Nat) :
    Two.step program (test 0 q c)=drain (charge (q+2*c)) := by
  rw [show charge (q+2*c)=charge q+c by unfold charge;omega,test]
  cases Drift.turn q <;> rfl

theorem drainPair (p : Nat) :
    Two.step program (drain (charge (p+2)))=drain (charge p) := by
  rw [show charge (p+2)=charge p+1 by unfold charge;omega]
  rfl

inductive Accepted : Config PC → Row → Prop
  | opening {x k r y} (h : Open x k r y) : Accepted (start r y) x
  | branch {x k r y} (h : Open x k r y) : Accepted (Return.branch r y) (run x 1)
  | bump {x r q c} (h : Ride x (r+1) q c) (p : Drift.turn q=true) :
      Accepted (Return.bump r q c) (run x 2)
  | moving {x r q c} (h : Ride x r q c) (pos : q≠0) : Accepted (test r q c) x
  | drain {x p} (h : Down x p) : Accepted (Return.drain (charge p)) x
  | halt {x y} (h : alarm.fires x) : Accepted ⟨.halt,0,y⟩ x

def sim : Two.Realizes program alarm where
  Rel := Accepted
  finish := by
    intro c x h done
    cases h with
    | halt g => exact ⟨0,g⟩
    | @branch x k r y _ => cases r <;> contradiction
    | @moving x r q c _ _ =>
      rw [test] at done
      cases e : Drift.turn q <;> rw [e] at done <;> contradiction
    | _ => contradiction
  advance := by
    intro c x h active
    cases h with
    | opening g =>
      refine ⟨1,by decide,?_,fun j hj => g.clear j (by omega)⟩
      rw [choose]
      exact .branch g
    | @branch x k r y g =>
      cases r with
      | zero =>
        cases y with
        | zero =>
          refine ⟨72,by decide,?_,?_⟩
          · rw [←run_add]
            exact .halt g.switch.report.1
          intro j hj
          rw [←run_add]
          exact g.switch.report.2 _ (by unfold lag;omega)
        | succ y =>
          refine ⟨10,by decide,?_,?_⟩
          · rw [←run_add]
            exact .halt g.strict.1
          intro j hj
          rw [←run_add]
          exact g.clear _ (by omega)
      | succ r =>
        cases y with
        | zero =>
          refine ⟨1,by decide,?_,?_⟩
          · rw [←run_add]
            exact .bump g.switch rfl
          intro j hj
          rw [←run_add]
          exact g.clear _ (by omega)
        | succ y =>
          refine ⟨511,by decide,?_,?_⟩
          · rw [←run_add]
            exact .opening g.step
          intro j hj
          rw [←run_add]
          exact g.silent _ (by omega)
    | bump g p =>
      refine ⟨254,by decide,?_,?_⟩
      · rw [plus _ _ _ p,←run_add]
        exact .moving g.next (by omega)
      intro j hj
      rw [←run_add]
      exact g.report.2 _ (by unfold lag;omega)
    | @moving x r q c g ne =>
      cases r with
      | zero =>
        refine ⟨16,by decide,?_,fun j hj => g.report.2 j (by unfold lag;omega)⟩
        rw [release]
        exact .drain g.release
      | succ r =>
        cases p : Drift.turn q
        · refine ⟨256,by decide,?_,fun j hj => g.report.2 _ (by unfold lag;omega)⟩
          rw [skip _ _ _ p]
          exact .moving g.next (by omega)
        refine ⟨2,by decide,?_,fun j hj => g.report.2 _ (by unfold lag;omega)⟩
        rw [take _ _ _ p]
        exact .bump g p
    | @drain x p g =>
      match p with
      | 0 =>
        exact ⟨57,by decide,.halt g.report.1,g.report.2⟩
      | 1 =>
        exact ⟨256,by decide,.drain (g.after 1 (by decide)),fun j hj => g.report.2 j (by unfold gap;omega)⟩
      | p+2 =>
        refine ⟨512,by decide,?_,fun j hj => g.report.2 j (by unfold gap;omega)⟩
        rw [drainPair]
        exact .drain (g.after 2 (by omega))
    | halt _ => exact False.elim (active rfl)

theorem initial (k r y : Nat) (a : r≤k) : sim.Rel (start r y) (seed k r y) :=
  Accepted.opening (setup k r y a)

theorem reaches (k r y : Nat) (a : r≤k) :
    Halts (Two.step program) (stopped program) (start r y) :=
  (sim.correct (initial k r y a)).mpr ⟨_,(timing k r y a).1⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
