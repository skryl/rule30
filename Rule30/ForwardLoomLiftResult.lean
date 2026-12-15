import Rule30.ForwardLoomLiftSensor

/-! The first D/E choice after d complete generated passes
is the physical input to the simultaneous record test. -/
namespace Rule30.SparseTag.Lift
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open Books (payload charge)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (d : Nat) (xs : Line) (b : Bool)

theorem samples :
    (gate d xs).sample (entry d xs false)=(!Duel.sense (joint d xs)) ∧
    (gate d xs).sample (entry d xs true)=Duel.sense (joint d xs) := phase d xs

theorem receives : (gate d xs).answer (entry d xs b)=b := by
  have h := ((gate d xs).letter (entry d xs true) (arrival d xs)).mpr rfl
  rw [Gate.answer,(samples d xs).2,beq_iff_eq] at h
  rw [Gate.answer,←h]
  cases b
  · rw [(samples d xs).1];simp
  rw [(samples d xs).2];simp

theorem parse (i : Nat) (v : Bits) :
    let c := clock d xs b
    c.parse (c.row (age d xs)) (3*i) v=true ↔
      b=true ∧ i=index d xs ∧ v=payload xs true := by
  dsimp only
  have e : raw d xs b=raw d xs true ↔ b=true := by
    constructor
    · intro h
      rw [←receives d xs b,entry,h,←entry,receives]
    rintro rfl
    rfl
  rw [←e]
  apply (clock d xs b).isolated (w:=raw d xs b) (j:=index d xs) rfl (arrival d xs) <;>
    rw [length] <;> unfold index <;> have := (lower d xs).1 <;> omega

theorem result :
    detector.eventually (start d xs b) ↔ charge xs≠0 ∨ b=true := by
  rw [start,Station.heard]
  change ForwardLoom.Weave.score (ForwardLoom.Books.word xs) ((gate d xs).answer (entry d xs b))
    ≠ForwardLoom.Books.limit xs.length ↔ _
  rw [receives,ForwardLoom.Books.verdict]

theorem intervention :
    detector.eventually (edit d xs b) ↔ charge xs≠0 ∨ b=false := by
  rw [edit,Station.reversed]
  change ForwardLoom.Weave.score (ForwardLoom.Books.word xs) (!(gate d xs).answer (entry d xs b))
    ≠ForwardLoom.Books.limit xs.length ↔ _
  rw [receives,ForwardLoom.Books.verdict,Bool.not_eq_true']

theorem detects :
    detector.eventually (code.row (raw d xs b)) ↔ Reaches (CTS.initial program (raw d xs b)) := by
  rw [encoded,result,source]

theorem observer :
    let c := clock d xs b
    detector.eventually c.x ↔ ∃ k,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 k 0 := by
  dsimp only
  rw [(actual d xs b).1,←encoded,detects]
  exact (clock d xs b).rawObserver (p:=target) (loaded d xs b) rfl

end Rule30.SparseTag.Lift
