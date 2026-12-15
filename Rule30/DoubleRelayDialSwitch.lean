import Rule30.DoubleRelayDialColumn

/-! After both source writes, change the same physical site at either
of two dates. The reports agree with the corresponding alternative
source for the entire suffix, including all regenerated older words. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (k : Nat) (b : Bool)

def point (s : Supply) (k : Nat) (b : Bool) :=
  atTurn s (4*k) (if b then 5 else 4)

def before (s : Supply) (k : Nat) (b : Bool) :=
  run (input s both) (Serial.writeTime (3*point s k b))

def edit (s : Supply) (k : Nat) (b : Bool) :=
  Mealy.change (program s) (pack both) (point s k b)

theorem exchangeable :
    state s both (point s k b)=pending true ∧
    state s (removed b) (point s k b)=pending false := by
  have l : (if b then 5 else 4)<phases s.later := by unfold phases;split <;> omega
  rw [point,(atStep _ _ _ _ l).1,(atStep _ _ _ _ l).1,seeded,seeded]
  cases b <;> exact ⟨rfl,rfl⟩

theorem pin :
    let x := before s k b
    (∀ j,flip x j≠x j ↔ j= -301) ∧ x (-301)=true ∧ flip x (-301)=false ∧
      run x 5903 7=true ∧ run (flip x) 5903 7=false := by
  have a := (execution s both).written (point s k b)
  rw [zero,(exchangeable s k b).1] at a
  exact ⟨one _,a.raw,a.switch.raw,a.arrival.2.now 9 (by decide),
    a.switch.arrival.2.now 9 (by decide)⟩

theorem changed (q : Bool) (t : Nat) :
    Mealy.report q (FiveRead.read (edit s k b)) t ↔
      ∃ i,t=Mealy.date i ∧
        (source s (if i<point s k b then both else removed b) i).tape.head?=some q := by
  obtain ⟨a,u⟩ := exchangeable s k b
  have e := Mealy.changedEvents (execution s both) (execution s (removed b)) a u q t
  rw [zero] at e
  rw [edit,e]
  apply exists_congr
  intro i
  by_cases h : i<point s k b <;> simp only [h,if_true,if_false,predicted,Option.some.injEq]

theorem after (q : Bool) (i : Nat) (u : point s k b≤i) :
    Mealy.report q (FiveRead.read (edit s k b)) (Mealy.date i) ↔
      (source s (removed b) i).tape.head?=some q := by
  rw [changed]
  constructor
  · rintro ⟨j,l,v⟩
    unfold Mealy.date at l
    rwa [show j=i by omega,if_neg (by omega)] at v
  exact fun v => ⟨i,rfl,by rwa [if_neg (by omega)]⟩

theorem replaced :
    let i := atTurn s (4*k) (s.later.length+5)
    let f := FiveRead.read (edit s k b)
    Mealy.report (removed b).1 f (Mealy.date i) ∧
      Mealy.report (removed b).2 f (Mealy.date (i+1)) ∧
      (source s (removed b) (i+3)).tape=payload (removed b) := by
  dsimp only
  have l : point s k b≤atTurn s (4*k) (s.later.length+5) := by
    unfold point atTurn;split <;> omega
  rw [after _ _ _ _ _ l,after _ _ _ _ _ (by omega),atTurn]
  have u : s.later.length+5<phases s.later := by unfold phases;omega
  rw [reached _ _ _ _ (by omega),Nat.add_assoc (phases s.later*(4*k)) _ 1,
    reached _ _ _ _ (by unfold phases;omega),Nat.add_assoc (phases s.later*(4*k)) _ 3,
    reached _ _ _ _ (by unfold phases;omega)]
  dsimp only [here]
  have a := (entrance (old s (4*k)) s.later (removed b) 0 (by decide)).1
  rw [Nat.add_zero] at a
  rw [seeded,a,(entrance _ _ _ 1 (by decide)).1,
    show s.later.length+5+3=s.later.length+8+0 by omega,(transfer _ _ _ _).1,bodyStart]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
