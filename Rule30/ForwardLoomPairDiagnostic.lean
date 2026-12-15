import Rule30.ForwardLoomPairTrial

/-! Every frame boundary in the parity family is a genuine memory
contact. A single-site edit there reverses the final answer, with
any number of frames before or after the intervention. -/
namespace Rule30.ForwardLoom.PairRead
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Tape Command applyTo build)
open Toggle (atSite)

def prior (u : Word) := pass read 0 (frames u)
def after (u v : Word) :=
  pass read 0 (tape v) ++ pass (revisit 0) 0 (tape (u++v))

theorem decompose (u v : Word) :
    commands (tape (u++v))=prior u++after u v := by
  have a : tape (u++v)=frames u++tape v := by simp [tape,frames,List.flatMap_append]
  have p : phase 0 (frames u)=0 := by
    apply Fin.ext
    dsimp only [phase]
    rw [size];simp
  rw [commands,zeroPhase,prior,after,a,split,p,List.append_assoc]

theorem lead (u v : Word) : ∃ w : Tape, build (after u v)=.swap::w := by
  cases v with
  | nil => exact ⟨_,rfl⟩
  | cons b v => cases b <;> exact ⟨_,rfl⟩

theorem live (u : Word) (s : State) (h : s≠.first) :
    (prior u).foldl applyTo s≠.first := by
  induction u generalizing s with
  | nil => exact h
  | cons b u ih =>
    cases s
    · exact False.elim (h rfl)
    · cases b
      · exact ih .second (by decide)
      exact ih .third (by decide)
    cases b
    · exact ih .third (by decide)
    exact ih .second (by decide)

def scanTape (v : Word) (s : State) := (pass read 0 (tape v)).foldl applyTo s

theorem separates (v : Word) (s : State) (h : s≠.first) :
    (scanTape v (other s)=.first ↔ scanTape v s≠.first) ∧ scanTape v s≠.second := by
  induction v generalizing s with
  | nil =>
    cases s
    · exact False.elim (h rfl)
    · exact ⟨iff_of_true rfl (by decide),by decide⟩
    exact ⟨iff_of_false (by decide) (by simp [scanTape,tape,frames,tailBits,pass,read,applyTo,turn]),by decide⟩
  | cons b v ih =>
    cases s
    · exact False.elim (h rfl)
    · cases b
      · exact ih .second (by decide)
      exact ih .third (by decide)
    cases b
    · exact ih .third (by decide)
    exact ih .second (by decide)

theorem opposite (u v : Word) (s : State) (h : s≠.first) :
    (after u v).foldl applyTo (other s)=.first ↔ (after u v).foldl applyTo s≠.first := by
  have r := separates v s h
  have a := (separates v (other s) (by cases s <;> simp_all [other])).2
  rw [after,List.foldl_append,List.foldl_append,confirmed,Ne,confirmed]
  unfold scanTape at a r
  simp [a,r.2,r.1]

def sensor (u v : Word) :=
  atSite (Switch.front (Switch.coast (ops (tape (u++v))).length) (build (after u v)))+2

def edit (u v : Word) :=
  Copy.flip (run (row (tape (u++v))) (1248*u.length)) (sensor u v)

theorem trialEq (u v : Word) : edit u v=trial (build (prior u)) (build (after u v)) .second := by
  have a : ops (tape (u++v))=build (prior u)++build (after u v) := by
    rw [ops,decompose,build,List.flatMap_append];rfl
  have b : initial (tape (u++v))=.second := by rw [initial,zeroPhase];rfl
  have e : 1248*u.length=78*(build (prior u)).length := by
    rw [Switch.length,prior,length,size];omega
  rw [edit,sensor,encoded,a,b,e];rfl

theorem diagnostic (u v : Word) :
    Prefix.alarm.eventually (edit u v) ↔ ¬marked (tape (u++v)) := by
  have h := live u .second (by decide)
  rw [trialEq,trialResult _ _ _ (lead u v) (by rw [Switch.effect];exact h),
    Switch.effect,Switch.effect,opposite _ _ _ h,classification,decompose,List.foldl_append,
    initial,zeroPhase]
  rfl

end Rule30.ForwardLoom.PairRead
