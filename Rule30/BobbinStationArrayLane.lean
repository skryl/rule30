import Rule30.BobbinStationArrayWatch

/-!
Five commands per independent cell. Its control bit is copied, then
complemented, then used as the enable of a NAND with live data. Clear
restores the entry condition for the next cell.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Motion (Tape)
open Stream (wire)
open Fresh (assign)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def cell (d : Bool) : List Op := [.erase,command d,.invert,.nand,.clear]
def deck : List Bool → List Op
  | [] => [.set]
  | d::s => cell d++deck s

def moment (i : Nat) := 1360*i

variable {x : Row} {v : Tape} {p d : Bool} {s : List Bool}

theorem head (s : List Bool) : ∃ o v, program (deck s)=controller o v := by
  cases s with
  | nil => exact ⟨.set,stop,rfl⟩
  | cons d s => exact ⟨.erase,wire [command d,.invert,.nand,.clear] (program (deck s)),rfl⟩

theorem next (h : Input x (wire (cell d) v) p) :
    Input (run x 1360) v false := by
  simp only [cell,wire] at h
  have z := h.round.round.round.round.round
  rw [←run_add,←run_add,←run_add,←run_add] at z
  exact z

theorem data (h : Input x (wire (cell d) v) false) :
    x (-272)=(!d) ∧ run x 280 1=(!d) ∧ run x 552 1=d ∧
    run x 816 6=(!d) ∧ run x 824 1=(!(d && run x 816 7)) ∧
    ∀ b, run (assign (run x 816) 7 b) 8 1=(!(d && b)) := by
  simp only [cell,wire] at h
  have e (a : Bool) : apply (command d) false a=(!d) := by cases d <;> rfl
  have l := h.round
  change Input (run x 272) _ false at l
  have a := l.run8.2
  have b := l.round
  rw [←run_add,e] at a b
  have c := b.run8.2
  have g := b.round
  rw [←run_add,show ∀ t, apply .invert (!d) t=d by intro _;simp [apply]] at c g
  have u := g.run8.2
  rw [←run_add] at u
  exact ⟨prediction h,a,c,g.data,u,fun r => (g.set r).1⟩

private theorem skip {o r : Op} (h : Input x (controller o (controller r v)) p)
    (no : o≠.erase) (t : Nat) (lt : t<272) : ¬detector.fires (run x t) := by
  intro z
  have a := implies z
  by_cases e : t=0
  · rw [e,run,Pair.detector,h.watch] at a
    exact no a.1
  exact Bank.gap h (by omega) lt a

theorem watch {r : Op} (h : Input x (wire (cell d) (controller r v)) p)
    (t : Nat) (lt : t<1360) :
    detector.fires (run x t) ↔ t=0 ∧ p=false ∧ d=true := by
  simp only [cell,wire] at h
  by_cases z : t=0
  · rw [z,run,test h,and_iff_right rfl]
  refine iff_of_false ?_ (by omega)
  by_cases a : t<272
  · exact fun w => Bank.gap h (by omega) a (implies w)
  have b := h.round
  have c := b.round
  have e := c.round
  have f := e.round
  rw [←run_add] at c
  rw [←run_add,←run_add] at e
  rw [←run_add,←run_add,←run_add] at f
  by_cases w : t<544
  · rw [show t=272+(t-272) by omega,run_add]
    exact skip b (by cases d <;> decide) _ (by omega)
  by_cases y : t<816
  · rw [show t=544+(t-544) by omega,run_add]
    exact skip c (by decide) _ (by omega)
  by_cases g : t<1088
  · rw [show t=816+(t-816) by omega,run_add]
    exact skip e (by decide) _ (by omega)
  rw [show t=1088+(t-1088) by omega,run_add]
  exact skip f (by decide) _ (by omega)

private theorem endQuiet (h : Input x (program [.set]) p) (t : Nat) :
    ¬detector.fires (run x t) := by
  intro f
  have z := implies f
  rw [Bank.alarm h (by decide)] at z
  change Input x (controller .set stop) p at h
  have a : run x 272 6=false := h.round.data
  exact Bool.false_ne_true (a.symm.trans z.2)

theorem schedule (h : Input x (program (deck s)) false) (t : Nat) :
    detector.fires (run x t) ↔ ∃ i, s[i]?=some true ∧ t=moment i := by
  induction s generalizing x t with
  | nil => exact iff_of_false (endQuiet h t) (by simp)
  | cons d s ih =>
    rw [program,deck,Stream.linked] at h
    change Input x (wire (cell d) (program (deck s))) false at h
    have c := next h
    by_cases e : t<1360
    · obtain ⟨o,v,hv⟩ := head s
      rw [hv] at h
      rw [watch h _ e]
      constructor
      · rintro ⟨rfl,_,rfl⟩
        exact ⟨0,rfl,rfl⟩
      rintro ⟨i,hi,eq⟩
      unfold moment at eq
      have a : i=0 := by omega
      subst i
      simp at hi
      exact ⟨eq,rfl,hi⟩
    rw [show t=1360+(t-1360) by omega,run_add,ih c]
    constructor
    · rintro ⟨i,h0,h1⟩
      exact ⟨i+1,by simpa using h0,by unfold moment at *;omega⟩
    rintro ⟨i,hi,eq⟩
    cases i with
    | zero => unfold moment at eq;omega
    | succ i =>
      exact ⟨i,by simpa using hi,by unfold moment at *;omega⟩

theorem select (u : List Bool)
    (h : Input x (program (deck (u++d::s))) false) :
    Input (run x (moment u.length)) (wire (cell d) (program (deck s))) false := by
  induction u generalizing x with
  | nil =>
    rw [List.nil_append,program,deck,Stream.linked] at h
    exact h
  | cons a u ih =>
    rw [List.cons_append,program,deck,Stream.linked] at h
    rw [List.length_cons,show moment (u.length+1)=1360+moment u.length by unfold moment;omega,
      run_add]
    exact ih (next h)

end Rule30.Quad.Command.BobbinStation.Bank.Array
