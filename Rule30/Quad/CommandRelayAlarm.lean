import Rule30.Quad.CommandRelayFinish

/-!
The first report on input 11 is removed by one change to a distant
stored bit. No other intervention is made. Both controllers return
to the same initial condition while the right sides remain different.
-/
namespace Rule30.Quad.Command.Relay
open Stream
open Fresh (assign)

def experiment (t : Nat) :=
  if t<7616 then run (initial true true) t else run replaced (t-7616)

theorem ordinaryReport (p q : Bool) (t : Nat) (ht : t<78880) :
    Pair.detector.fires (run (initial p q) t) ↔ t=78336 ∧ p=true ∧ q=true := by
  have h : Input (initial p q) P.wire true := prepared _ _ _
  rw [monitor h t ht,(finalAnswers p q).1,Pair.nand]
  simp

theorem changedReport (t : Nat) (ht : t<78880) :
    ¬ Pair.detector.fires (experiment t) := by
  rw [experiment]
  split
  · rw [ordinaryReport _ _ _ ht]
    omega
  have h : Input (initial true true) P.wire true := prepared _ _ _
  have k := Recall.keep (continuing h 28) (j:=1625) (by decide) false
  have a : Input replaced (current P 28).wire (prior (initial true true) 28) := by
    rw [intervention.2];exact k
  rw [watchAt (by decide) a _ (by omega)]
  intro g
  exact Bool.noConfusion ((finalAnswers true true).2.symm.trans g.2)

theorem different (n : Nat) :
    Rightmost (run (initial true true) (7616+n)) (experiment (7616+n)) (1625+↑n) := by
  have e : Rightmost (run (initial true true) 7616) replaced 1625 := by
    rw [intervention.2]
    constructor
    · rw [assign,if_pos rfl,intervention.1]
      decide
    intro j hi
    rw [assign,if_neg (by omega)]
  rw [experiment,if_neg (by omega),show 7616+n-7616=n by omega,run_add]
  exact e.after n

theorem continued :
    Input (experiment 78880) P.wire true ∧
    Compact.Suffix (experiment 78880) 1 (advance (advance changed3 l3.script) finish) := by
  obtain ⟨⟨_,h⟩,s,_⟩ := editedStage3.2
  have u := close h
  have z := packed h s
  rw [updates.2.2.2,←run_add] at u z
  exact ⟨u,z⟩

end Rule30.Quad.Command.Relay
