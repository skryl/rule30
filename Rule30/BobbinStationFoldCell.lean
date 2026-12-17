import Rule30.BobbinStationFoldWatch

/-!
A five-command cell. A standard cell combines its incoming flag and
the new bit by OR. An initial cell instead inverts the flag once, so
that the two-input NAND becomes a conjunction.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Stream (wire)
open Motion (Tape)
open Array (command)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def middle (h d : Bool) : Op := if h then .keep else if d then .clear else .invert
def last (h : Bool) : Op := if h then .invert else .keep
def cell (h d : Bool) : List Op := [.invert,command (h || d),middle h d,.invert,last h]
def answer (h d b : Bool) := if h then !b else b || d
def two (h d b : Bool) := if h || d then !b else b
def three (h d b : Bool) := if h then !b else !(b || d)

def flag (h d b : Bool) (t : Nat) :=
  (t=0 ∧ b=false ∧ (h || d)=true) ∨ (t=816 ∧ h=false ∧ (b || d)=true)

variable {x : Row} {v : Tape} {h d b : Bool} {o : Op}

theorem path (a : Input x (wire (cell h d) v) b) :
    Input (run x 272) (wire [command (h || d),middle h d,.invert,last h] v) (!b) ∧
    Input (run x 544) (wire [middle h d,.invert,last h] v) (two h d b) ∧
    Input (run x 816) (wire [.invert,last h] v) (three h d b) ∧
    Input (run x 1088) (wire [last h] v) (!(three h d b)) ∧
    run x 1096 1=answer h d b ∧
    Input (run x 1360) v (answer h d b) := by
  simp only [cell,wire] at a ⊢
  have w (z : Bool) : apply (command (h || d)) (!b) z=two h d b := by
    cases h <;> cases d <;> cases b <;> rfl
  have e (z : Bool) : apply (middle h d) (two h d b) z=three h d b := by
    cases h <;> cases d <;> cases b <;> rfl
  have f (z : Bool) : apply (last h) (!(three h d b)) z=answer h d b := by
    cases h <;> cases d <;> cases b <;> rfl
  have c := a.round
  rw [show ∀ q, apply .invert b q=(!b) by intro _;rfl] at c
  have l := c.round
  rw [←run_add,w] at l
  have m := l.round
  rw [←run_add,e] at m
  have r := m.round
  rw [←run_add,show ∀ p q, apply .invert p q=(!p) by intros;rfl] at r
  have y := r.run8.2
  have u := r.round
  rw [←run_add,f] at y u
  exact ⟨c,l,m,r,y,u⟩

theorem observed (a : Input x (wire (cell false d) v) b) :
    x (-272)=(!d) ∧ run x 272 0=d ∧
    run x 824 1=(b || d) ∧ run x 1088 6=(!(b || d)) ∧ run x 1096 1=(b || d) := by
  obtain ⟨c,_,e,g,f,_⟩ := path a
  simp only [cell,wire,Bool.false_or] at a c e g
  have v : run x 272 0=d := by
    have t := c.block 271 (by decide)
    rw [←show (-271:Int)+↑(271:Nat)=0 by decide,←t]
    cases d <;> decide +kernel
  have w := e.run8.2
  rw [←run_add,apply,three] at w
  have z := g.data
  rw [three] at z
  exact ⟨prediction a,v,by simpa using w,by simpa using z,f⟩

private theorem denied (h d : Bool) :
    ¬(command (h || d)=.invert ∧ middle h d=.keep) := by
  cases h <;> cases d <;> decide

theorem checks (a : Input x (wire (cell h d) (controller o v)) b) (no : o≠.keep)
    (t : Nat) (lt : t<1360) :
    detector.fires (run x t) ↔ flag h d b t := by
  obtain ⟨c,l,m,r,_⟩ := path a
  simp only [cell,wire] at a c l m r
  rw [flag]
  by_cases u : t<272
  · rw [interval a _ u]
    have w : command (h || d)=.keep ↔ (h || d)=true := by
      cases h <;> cases d <;> decide
    rw [w]
    simp [show t≠816 by omega]
  by_cases g : t<544
  · rw [show t=272+(t-272) by omega,run_add,interval c _ (by omega)]
    exact iff_of_false (fun z => denied h d ⟨z.2.1,z.2.2.2⟩) (by omega)
  by_cases w : t<816
  · rw [show t=544+(t-544) by omega,run_add,interval l _ (by omega)]
    exact iff_of_false (fun z => by cases z.2.2.2) (by omega)
  by_cases f : t<1088
  · rw [show t=816+(t-816) by omega,run_add,interval m _ (by omega)]
    have e : (three h d b=false ∧ last h=.keep) ↔ (h=false ∧ (b || d)=true) := by
      cases h <;> cases d <;> cases b <;> decide
    rw [e]
    simp only [and_iff_right rfl,true_and]
    exact ⟨fun z => Or.inr ⟨by omega,z.2⟩,fun z =>
      ⟨by omega,(z.resolve_left (by omega)).2⟩⟩
  rw [show t=1088+(t-1088) by omega,run_add,interval r _ (by omega)]
  exact iff_of_false (fun z => no z.2.2.2) (by omega)

end Rule30.Quad.Command.BobbinStation.Bank.Fold
