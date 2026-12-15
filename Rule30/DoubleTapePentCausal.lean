import Rule30.DoubleTapePentTrial
import Rule30.DoubleTapePentCode

/-!
A one-site counterfactual at any of the four writes of either bit
in any of the n high pairs changes the succeeding Y computation and
suppresses the detector forever. Both tests use the same initial row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Trial
open Two.Feedback
open Five.Fourth.Edit (Index out)
set_option Elab.async false

def instant (j : Nat) (side : Bool) (r : Index) :=
  8756*(j+1)+Alter.date side r
def switch (n j : Nat) (side : Bool) (r : Index) :=
  Alter.changed (run (row n) (8756*(j+1))) side r
def alt (n j : Nat) (side : Bool) (r : Index) (t : Nat) :=
  if t<instant j side r then run (row n) t
  else run (switch n j side r) (t-instant j side r)

def fourth (x : Row) := value (Limb.observed true (Y x) (Limb.write 3))
def plain (n : Nat) := run (row n) (8756*(n+1))
def altered (n j : Nat) (side : Bool) (r : Index) := alt n j side r (8756*(n+1))

def code :=
  Report.encoder (fun w => script w.length) (fun w => w.length+4) (fun _ => 4)

theorem physical (w : List Bool) : code.row w=row w.length :=
  Report.physical _ _ _ _

variable {n j : Nat} {q : State} {x : Row}

theorem one (n j : Nat) (side : Bool) (r : Index) (a : Int) :
    switch n j side r a≠run (row n) (instant j side r) a ↔ a=Alter.site side r := by
  rw [switch,instant,run_add]
  exact Alter.one _ _ _ _

theorem returned (lt : j<n) (side : Bool) (r : Index) :
    Ready n (j+2) (run (switch n j side r) (8756-Alter.date side r)) (out r) := by
  have h := bank n j (Nat.le_of_lt lt)
  exact Alter.reroute (h.higher lt) h.2 side r

theorem reduced (r : Index) : route (out r)=if r=0 then 0 else 1 := by decide +revert +kernel

theorem intervention (lt : j<n) (side : Bool) (r : Index) :
    Result (altered n j side r) (out r) ∧
    ∀ t, ¬Report.alarm.fires (alt n j side r t) := by
  have cut := returned lt side r
  obtain ⟨a,b⟩ := cut.continue_at lt
  have small := Alter.bounds side r
  have early : instant j side r<8756*(n+1) := by unfold instant;omega
  refine ⟨?_,?_⟩
  · rw [altered,alt,if_neg (by omega)]
    rw [←run_add,show 8756-Alter.date side r+8756*(n-(j+1))=
      8756*(n+1)-instant j side r by unfold instant;omega] at a
    exact a
  intro t
  rw [alt]
  split
  · rw [(normal n).2]
    unfold day
    omega
  have p := cut.delay (by omega) (by omega) b
  rw [p, reduced]
  split <;> exact fun h => (by decide : ¬ _) h.2

theorem Result.charge (a : Result x q) :
    (fourth x+(route q).val)%4=2 := a.2.2.2.2

theorem Result.bound (_a : Result x q) : fourth x<4 := by
  rw [fourth,Y]
  have e := Five.PairLatch.bound (Limb.observed true (run x 6566) (Limb.write 3))
  exact e

theorem causal (lt : j<n) (side : Bool) (r : Index) :
    let a := plain n
    let b := altered n j side r
    (∀ t, Report.alarm.fires (run (row n) t) ↔ t=day n) ∧
    (∀ t, ¬Report.alarm.fires (alt n j side r t)) ∧
    Pent.read (Y a)=3 ∧ Pent.read (Y b)=(if r=0 then 0 else 1) ∧
    Limb.observed true (Y a) Five.Fourth.source=finish.bits ∧
    Limb.observed true (Y b) Five.Fourth.source=finish.bits ∧
    fourth a=3 ∧ fourth b=(if r=0 then 2 else 1) ∧
    Pent.read (Z a)=2 ∧ Pent.read (Z b)=4 := by
  obtain ⟨m,h⟩ := normal n
  obtain ⟨v,w⟩ := intervention lt side r
  have g := m.charge
  have u := v.charge
  have z := m.bound
  have e := v.bound
  rw [show (route 3).val=3 by rfl] at g
  rw [reduced] at u
  refine ⟨h,w,m.2.1,v.2.1.trans (reduced _),m.2.2.1.input,v.2.2.1.input,?_,?_,
    m.2.2.2.1,?_⟩
  · unfold plain
    omega
  · split
    · rw [if_pos (by assumption),show (0:State).val=0 by rfl] at u
      omega
    rw [if_neg (by assumption),show (1:State).val=1 by rfl] at u
    omega
  rw [v.2.2.2.1,reduced,failure]
  split <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Trial
