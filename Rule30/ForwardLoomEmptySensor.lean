import Rule30.ForwardLoomEmptyTrace

/-! At each optional write, the second pass changes the live
two-bit register exactly as the corresponding source pair changes
the slot. There is no change for an omitted pair. -/
namespace Rule30.ForwardLoom.PairRead.Empty
open Switch (State Command applyTo build)
open Toggle (atSite)

def prior (u v : Word) :=
  PairRead.pass (literal seek) 0 (input (u++v)) ++
    (reset 0 :: PairRead.pass (literal advance) 0 (input u))

def after (v : Word) :=
  PairRead.pass (literal advance) 0 (frames v) ++ [emit]

theorem decompose (u v : Word) :
    commands (input (u++v))=prior u v++after v := by
  have a : input (u++v)=input u++frames v := by
    simp [input,frames,List.flatMap_append]
  have b : PairRead.pass (literal advance) 0 (input (u++v))=
      PairRead.pass (literal advance) 0 (input u) ++ PairRead.pass (literal advance) 0 (frames v) := by
    rw [a,PairRead.split,beginPhase]
  rw [commands,beginPhase,b,prior,after]
  simp [List.append_assoc]

theorem lead (v : Word) : ∃ w : Switch.Tape, build (after v)=.swap::w := by
  cases v with
  | nil => exact ⟨_,rfl⟩
  | cons b v => cases b <;> exact ⟨_,rfl⟩

theorem value (w : Word) :
    (PairRead.pass (literal advance) 0 (frames w)).foldl applyTo .second=balance w ∧
    (PairRead.pass (literal advance) 0 (frames w)).foldl applyTo .third=other (balance w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    cases b
    · have a : balance (false::w)=balance w := by simp [balance,weight,List.count_cons]
      rw [a];exact ih
    rw [increased,show other (other (balance w))=balance w by cases balance w <;> rfl]
    exact ⟨ih.2,ih.1⟩

theorem carried (u v : Word) :
    (prior u v).foldl applyTo .second=other (balance u) := by
  rw [prior,List.foldl_append,folded]
  change (reset 0 :: PairRead.pass (literal advance) 0 (input u)).foldl applyTo
    ((writes 0 (frames (u++v))).foldl seek .first)=_
  rw [(hold _).1]
  exact (value u).2

theorem alternate (s : State) (h : s≠.first) (v : Word) :
    (after v).foldl applyTo (other s)=.first ↔ (after v).foldl applyTo s≠.first := by
  rw [after,List.foldl_append,List.foldl_append]
  cases s
  · exact False.elim (h rfl)
  · rw [show other .second=.third from rfl,(value v).2,(value v).1]
    unfold balance;split <;> decide
  rw [show other .third=.second from rfl,(value v).1,(value v).2]
  unfold balance;split <;> decide

def clock (u v : Word) := 312*((input (u++v)).length+1+(input u).length)

def sensor (u v : Word) :=
  atSite (Switch.front (Switch.coast (ops (input (u++v))).length) (build (after v)))+2

theorem raw (u v : Word) :
    ops (input (u++v))=build (prior u v)++build (after v) ∧
    initial (input (u++v))=.second ∧ clock u v=78*(build (prior u v)).length := by
  refine ⟨?_,?_,?_⟩
  · rw [ops,decompose,build,List.flatMap_append];rfl
  · rw [initial,beginPhase];rfl
  rw [clock,Switch.length,prior,List.length_append,PairRead.length,List.length_cons,PairRead.length]
  omega

theorem sensorValue (u v : Word) :
    run (row (input (u++v))) (clock u v) (sensor u v)=decide (weight u%2=0) := by
  obtain ⟨a,b,e⟩ := raw u v
  rw [sensor,row,encoding,Switch.encoded,a,b,e,Switch.row]
  have p := Switch.current (build (prior u v)) (build (after v))
    (Switch.packet (Switch.base (build (prior u v)++build (after v))) .second)
  dsimp only at p
  rw [p.2,Switch.effect,carried,balance]
  split <;> simp_all [other]

end Rule30.ForwardLoom.PairRead.Empty
