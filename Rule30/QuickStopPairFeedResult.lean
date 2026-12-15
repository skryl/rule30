import Rule30.QuickStopPairFeedDamage

/-! For every actual delivery, changing 01 to any of the other
three pairs makes the site-3 clock persist forever. The twelve changed
copies serve only as physical dependency checks. -/
namespace Rule30.Quick.Stop.Free.Port.PairFeed

def entry : Bool → Bool → Change → Nat × Nat
  | false, false, .low => (8,17)
  | false, false, .high => (29,9)
  | false, false, .both => (3,8)
  | false, true, .low => (31,18)
  | false, true, .high => (21,22)
  | false, true, .both => (3,8)
  | true, false, .low => (21,15)
  | true, false, .high => (4,19)
  | true, false, .both => (2,17)
  | true, true, .low => (16,9)
  | true, true, .high => (25,6)
  | true, true, .both => (2,9)

def index (late other : Bool) (d : Change) : Fin (state false).size :=
  ⟨(entry late other d).2,by cases late <;> cases other <;> cases d <;> decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem check (late other : Bool) (d : Change) :
    let z := patch d (arrivalWord late other)
    let k := (entry late other d).1
    z%2^20=0xa5a8e ∧ clear z k=true ∧
    raw z k%2^35=(state false).get (index late other d) := by
  cases late <;> cases other <;> cases d <;> exact ⟨rfl,rfl,rfl⟩

theorem silent (late other : Bool) (d : Change) :
    Fresh.Silent (altered late other d) := by
  rw [edited]
  obtain ⟨p,e,z⟩ := check late other d
  exact Fresh.silence (Port.init p) (east _ _) e z

def experiment (late other : Bool) (d : Change) (t : Nat) :=
  if t<tick late then run (normal late other) t
  else run (altered late other d) (t-tick late)

theorem cancel (late other : Bool) (d : Change) :
    (∀ t,experiment late other d t 3=idle t) ∧
    ∀ t,¬Tandem.alarm (experiment late other d) t := by
  have q (t : Nat) : experiment late other d t 3=idle t := by
    rw [experiment]
    split
    · apply (finish _ _).2.1
      have h := date (inA late other) (inB late other)
      unfold tick at *
      split at * <;> omega
    rw [(silent late other d).1,idle,idle,show (t-tick late)%11=t%11 by
      cases late <;> unfold tick at * <;> simp at * <;> omega]
  exact ⟨q,fun _ => Tandem.quiet (fun j _ => q j)⟩

theorem contrast (late other : Bool) (d : Change) :
    (∃ t,reports (normal late other) t) ∧
    tape (run (normal late other) (tick late))=dropPrefix late other ++ Tandem.code ∧
    tape (altered late other d)=dropPrefix late other ++ pair d ∧
    (∀ t,experiment late other d t 3=idle t) ∧
    ∀ t,¬Tandem.alarm (experiment late other d) t :=
  ⟨⟨_,((finish _ _).2.2.1 _).2 rfl⟩,(delivered late other).2.2,
    (alteration late other d).1,cancel late other d⟩

end Rule30.Quick.Stop.Free.Port.PairFeed
