import Rule30.BobbinStationPath

/-! A diagnostic change to one remote site, after both inputs have
been combined and the control flag reset, removes every report. -/
namespace Rule30.Quad.Command.BobbinStation
open Stream (wire)
open Fresh (assign)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def issueList := script.take 28
def listenList := script.drop 28

def comparison (n : Nat) : Row := assign (run (input n true true) 7616) 1625 false

def experiment (n t : Nat) :=
  if t<7616 then run (input n true true) t else run (comparison n) (t-7616)

theorem split : script=issueList++listenList := (List.take_append_drop _ _).symm
theorem beginCount : issueList.length*272=7616 := by rw [issueList,List.length_take,count];decide
theorem endCount : listenList.length*272=70720 := by rw [listenList,List.length_drop,count]

theorem clear : Op.erase∉listenList := by
  have h := clean
  rw [split,List.mem_append] at h
  exact fun p => h (Or.inr p)

variable (n : Nat)

theorem contrast :
    run (input n true true) 7616 1625=true ∧
    comparison n 1625=false ∧
    ∀ i, i≠1625 → comparison n i=run (input n true true) 7616 i :=
  ⟨(common n _ _ 7616 (by decide) _ (by decide)).trans Relay.intervention.1,
    by rw [comparison,assign,if_pos rfl],fun _ h => by rw [comparison,assign,if_neg h]⟩

private theorem altered :
    (∃ b, Input (comparison n) (wire listenList (afterScript n)) b) ∧
    ∃ c, Input Relay.replaced (wire listenList oldTail) c := by
  have h := ready n true true
  have g := reference true true
  rw [split,Stream.linked] at h g
  have a := change h 1625 (by decide) false
  have b := change g 1625 (by decide) false
  rw [beginCount] at a b
  exact ⟨a,by rw [Relay.intervention.2];exact b⟩

theorem agreement (t : Nat) (b : t≤70720) :
    Same (run (comparison n) t) (run Relay.replaced t) := by
  obtain ⟨⟨_,h⟩,_,g⟩ := altered n
  apply earlier h g _ _ (by rw [endCount];exact b)
  rw [comparison,Relay.intervention.2]
  exact (common n true true _ (by decide)).set _ _

theorem redirected : Relay.Events (experiment n) true false true false true := by
  apply transfer _ Relay.alternative
  intro t b
  rw [experiment,Relay.experiment]
  split
  · exact common n true true t b
  exact agreement n _ (by omega)

theorem cleared : run (comparison n) 70720 6=false := by
  have h : Input (Relay.initial true true) Relay.P.wire true := prepared _ _ _
  have h' := Recall.keep (continuing h 28) (j:=1625) (by decide) false
  have k : Input Relay.replaced (current Relay.P 28).wire
      (prior (Relay.initial true true) 28) := by
    rw [Relay.intervention.2]
    exact h'
  have b := (computer k 259).2
  change (!(run Relay.replaced 70720 6))=run Relay.replaced 70456 1 at b
  rw [(Relay.finalAnswers true true).2] at b
  rw [agreement n 70720 (by decide) 6 (by decide)]
  exact Bool.not_inj b

theorem silent (t : Nat) : ¬Pair.detector.fires (experiment n t) := by
  rw [experiment]
  split
  · rw [observes,report]
    omega
  obtain ⟨b,h⟩ := (altered n).1
  have x : Input (comparison n) (supply (extend listenList n)) b := by
    rw [supply,extend,Stream.linked]
    exact h
  rw [exit x clear,endCount,cleared]
  simp

theorem distinct (t : Nat) :
    Rightmost (run (input n true true) (7616+t)) (experiment n (7616+t)) (1625+↑t) := by
  have a : Rightmost (run (input n true true) 7616) (comparison n) 1625 :=
    ⟨by rw [(contrast n).1,(contrast n).2.1];decide,
      fun _ h => ((contrast n).2.2 _ (by omega)).symm⟩
  rw [run_add,experiment,if_neg (by omega),Nat.add_sub_cancel_left]
  exact a.after t

end Rule30.Quad.Command.BobbinStation
