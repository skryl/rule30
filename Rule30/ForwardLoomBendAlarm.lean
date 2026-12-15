import Rule30.ForwardLoomBendLight

/-! A fixed predicate on nine ordinary cells. No time, launch
address or length is supplied to this detector. -/
namespace Rule30.ForwardLoom.Bend

def Gate (x : Row) := Stamp x ∧ x (-65)=false
def Alarm (x : Row) := Gate x ∧ x (-4)=true

variable (n : Nat) {t : Nat}

theorem before (h : t<deadline n) :
    ¬Gate (run (seed n false) t) := by
  intro e
  let u := deadline n-t
  have b : Stamp (clock u) := by
    intro j
    rw [show (u:Int)=↑(deadline n)-↑t by unfold u;omega,← visible n (by omega) _ (by omega)]
    exact e.1 j
  have d := bound u b
  exact Bool.false_ne_true (e.2.symm.trans (exclude n (by unfold u at d;omega)))

theorem mark : Gate (run (seed n false) (deadline n)) := by
  constructor
  · intro j
    rw [visible n (by omega) _ (by omega),Int.sub_self]
    exact finalStamp.1 j
  rw [deadline,behind n _ _ (by decide),day]
  change clock (↑(deadline n)-↑(deadline n)) (-65)=false
  rw [Int.sub_self]
  exact finalStamp.2

theorem normal : Alarm (run (seed n false) (deadline n)) :=
  ⟨mark n,(physical n false).2.2.2.2.2⟩

theorem quiet (t : Nat) : ¬Alarm (run (idle n) t) := by
  have z : run (idle n) t=clock (↑(deadline n)-↑t) := by
    funext i
    rw [still,day]
  rw [z]
  intro a
  by_cases h : deadline n≤t
  · let d := t-deadline n
    rw [show (↑(deadline n):Int)-↑t= -↑d by unfold d;omega] at a
    exact Bool.false_ne_true ((late d a.1.1).symm.trans a.2)
  let u := deadline n-t
  rw [show (↑(deadline n):Int)-↑t= ↑u by unfold u;omega] at a
  have b := bound u a.1.1
  rw [show u=85 by unfold u at *;omega] at a
  exact Bool.false_ne_true (a.1.2.symm.trans oldStamp.2)

theorem detects (b : Bool) :
    (∃ u, Alarm (run (input n b) u)) ↔ b=true := by
  cases b
  · exact ⟨fun ⟨u,h⟩ => False.elim (quiet n u h),fun h => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,normal n⟩⟩

theorem first (b : Bool) :
    (Alarm (run (input n b) t) ∧ ∀ u<t, ¬Alarm (run (input n b) u)) ↔
    b=true ∧ t=deadline n := by
  constructor
  · intro e
    have r := (detects n b).mp ⟨t,e.1⟩
    subst b
    refine ⟨rfl,?_⟩
    have v : ¬ t<deadline n := fun h => before n h e.1.1
    have w : ¬ deadline n<t := fun h => e.2 _ h (normal n)
    omega
  rintro ⟨rfl,rfl⟩
  exact ⟨normal n,fun _ h u => before n h u.1⟩

end Rule30.ForwardLoom.Bend
