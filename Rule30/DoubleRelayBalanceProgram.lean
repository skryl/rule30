import Rule30.DoubleRelayBalanceAlarm

/-!
Ordinary cancellation with independent natural inputs. The two live
counter heads advance toward one another at every positive passage.
An exhausted register stops the machine if the other is nonzero.
The simultaneous zero case stays on a physical silent half-line.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler

inductive PC where
  | first | second | last | spin | halt
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .first => .decX .second .last
  | .second => .decY .first .halt
  | .last => .decY .halt .spin
  | .spin => .decX .spin .spin
  | .halt => .halt

def start (r y : Nat) : Config PC := ⟨.first,r,y⟩
def second (r y : Nat) : Config PC := ⟨.second,r,y⟩
def last (y : Nat) : Config PC := ⟨.last,0,y⟩

inductive Accepted : Config PC → Row → Prop
  | first {x r y} (h : Dock x (load y) r) :
      Accepted (start r y) (Contact.place x r)
  | second {x r y} (h : Dock x (load y) (r+1)) :
      Accepted (Balance.second r y) (run (Contact.place x (r+1)) 2)
  | last {x y} (h : Dock x (load y) 0) :
      Accepted (Balance.last y) (run (Contact.place x 0) 2)
  | spin {x} (s : Stripe x) : Accepted ⟨.spin,0,0⟩ x
  | under {x r} (h : Dock x (load 0) (r+1)) :
      Accepted ⟨.halt,r,0⟩ (run (Contact.place x (r+1)) 3)
  | over {x y} (h : Dock x (load (y+1)) 0) :
      Accepted ⟨.halt,0,y⟩ (run (Contact.place x 0) 13)

theorem Dock.finish {x : Row} {r y : Nat} (h : Dock x (load y) r)
    (ne : r≠y) (t : Nat) (ok : t≤512*r+13) :
    alarm.eventually (run (Contact.place x r) t) := by
  obtain ⟨a,v⟩ := h.iff.mpr ne
  have u : t≤a := Nat.le_of_not_gt (fun g => h.before a (by omega) v)
  exact ⟨a-t,by rw [←run_add,Nat.add_sub_of_le u];exact v⟩

def sim : Two.Realizes program alarm where
  Rel := Accepted
  finish := by
    intro c x h done
    cases h with
    | under g => exact g.finish (by omega) 3 (by omega)
    | over g => exact g.finish (by omega) 13 (by omega)
    | _ => contradiction
  advance := by
    intro c x h active
    cases h with
    | @first x r y g =>
      refine ⟨2,by decide,?_,fun j hj => g.before j (by omega)⟩
      cases r
      · exact .last g
      exact .second g
    | @second x r y g =>
      cases y with
      | zero =>
        refine ⟨1,by decide,?_,?_⟩
        · rw [←run_add]
          exact .under g
        intro j hj
        rw [←run_add]
        exact g.before _ (by omega)
      | succ y =>
        refine ⟨510,by decide,?_,?_⟩
        · rw [←run_add,show 2+510=512 by rfl,Contact.go]
          have a := g.step
          rw [decrease] at a
          exact .first a
        intro j hj
        rw [←run_add]
        exact g.before _ (by omega)
    | @last x y g =>
      refine ⟨11,by decide,?_,?_⟩
      · rw [←run_add]
        cases y
        · have e : Contact.place x 0=x := by funext j;simp [Contact.place]
          rw [e]
          exact .spin (calibrated g)
        exact .over g
      intro j hj
      rw [←run_add]
      exact g.before _ (by omega)
    | spin s =>
      refine ⟨1,by decide,.spin s.next,?_⟩
      exact fun j _ => (s.many j).quiet
    | under _ => exact False.elim (active rfl)
    | over _ => exact False.elim (active rfl)

theorem initial (r y : Nat) : sim.Rel (start r y) (seed r y) :=
  Accepted.first (setup (loaded y) r)

theorem running (x y i : Nat) (a : i≤x) (b : i≤y) :
    sim.Rel (start (x-i) (y-i)) (run (seed x y) (512*i)) := by
  have h := (setup (loaded y) x).iter i a
  change Dock _ (remain i y) _ at h
  rw [remainOld _ _ b] at h
  rw [seed,Contact.posted _ _ _ a]
  exact Accepted.first h

theorem correct (r y : Nat) :
    Halts (Two.step program) (stopped program) (start r y) ↔ r≠y :=
  (sim.correct (initial r y)).trans (compare _ _)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
