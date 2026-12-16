import Rule30.DoubleRelayBobbinTrackSoloFenceReefShield

/-! One exposed bit selects 00 at the same station after an arbitrarily long flight. Even an adversarial eastern tail cannot alter this decision. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

variable {x : Row} {n : Nat}

/-- Just before the cap. The voltage ray and everything east of
it are free. -/
def Port (x : Row) (n : Nat) := ∀i<(15:Int)*↑n+2,x i=stock (i+12)

theorem Port.common (h : Port x n) {i : Int} (a : i≤15*↑n) :
    run x 1 i=stock i := by
  rw [run,run,step,h _ (by omega),h _ (by omega),h _ (by omega),
    show i-1+12=i+12-1 by omega,show i+1+12=i+12+1 by omega,rule]
  exact cycle (by omega)

theorem Port.sense (h : Port x n) :
    run x 1 (15*↑n+1)=!x (15*↑n+2) := by
  let d := (15:Int)*↑n
  have f : x d=true := (h _ (by unfold d;omega)).trans
    ((cycle (j:=12) (by unfold d;omega)).trans (by decide))
  have g : x (d+1)=false := (h _ (by unfold d;omega)).trans
    ((cycle (j:=13) (by unfold d;omega)).trans (by decide))
  change run x 1 (d+1)=!x (d+2)
  rw [run,run,step,Int.add_sub_cancel,show d+1+1=d+2 by omega,f,g]
  simp [localRule]

theorem Port.on (h : Port x n) (v : x (15*↑n+2)=true) :
    Front (run x 1) (15*↑n) true := by
  constructor
  · intro i g
    exact (h.common (by omega)).trans (cycle (by omega))
  refine ⟨?_,by rw [h.sense,v];rfl,?_⟩
  · rw [h.common (by omega),cycle (j:=0) (by omega)]
    decide
  rw [run,run,step,show (15:Int)*↑n+2-1=15*↑n+1 by omega,h _ (by omega),
      cycle (j:=13) (by omega),v]
  simp [localRule,show stock 13=false by decide]

theorem Port.off (h : Port x n) (v : x (15*↑n+2)=false) :
    Clear (run x 1) (15*↑n) := by
  intro i a
  by_cases q : i≤15*↑n
  · exact (h.common q).trans (cycle (by omega))
  rw [show i=15*↑n+1 by omega,h.sense,v,cycle (j:=1) (by omega)]
  decide

theorem Port.armed (h : Port x n) : ¬bell x 0 := by
  have a : x 0=true := h 0 (by omega)
  exact fun z => Bool.false_ne_true (z.1.symm.trans a)

/-- A full two-way control at a generated voltage. -/
theorem Port.readout (h : Port x n) (l : 0<n) :
    (∀j<1+30*n,¬bell x j) ∧ (bell x (1+30*n) ↔ x (15*↑n+2)=true) := by
  have q (j : Nat) : bell x (1+j) ↔ bell (run x 1) j := by
    rw [bell,bell,←run_add,←run_add,←Nat.add_assoc]
  cases v : x (15*↑n+2)
  · constructor
    · intro j a
      cases j with
      | zero => exact h.armed
      | succ j =>
        rw [Nat.add_comm,q]
        exact mute (h.off v) (by omega)
    rw [q]
    exact iff_of_false (mute (h.off v) (by omega)) (by decide)
  have e := first l (h.on v)
  constructor
  · intro j a
    cases j with
    | zero => exact h.armed
    | succ j =>
      rw [Nat.add_comm,q]
      exact e.2 _ (by omega)
  rw [q]
  exact iff_of_true e.1 rfl

def set (x : Row) (n : Nat) (b : Bool) : Row :=
  fun i => if i=15*↑n+2 then b else x i

theorem Port.edit (h : Port x n) (l : 0<n) (b : Bool) :
    (∀j<1+30*n,¬bell (set x n b) j) ∧
      (bell (set x n b) (1+30*n) ↔ b=true) := by
  have e : Port (set x n b) n := by
    intro i a
    rw [set,if_neg (by omega),h i a]
  simpa [set] using e.readout l

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
