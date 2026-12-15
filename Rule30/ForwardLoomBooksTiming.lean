import Rule30.ForwardLoomBooksSensor

/-! Compute the common strobe directly from the frame substitution
on x. D and E as the leading frame use one and the same schedule. -/
namespace Rule30.SparseTag.Books
open ForwardLoom.Escort (Gate)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (state elapsed seed)

variable (xs : Line) (b : Bool)

def age := Record.schedule (size xs) (tail xs)

theorem fixed : age xs=launch (Duel.address (size xs)) (payload xs true)-entry xs true := by
  rw [age,Record.strobe,payload,if_pos rfl,List.append_nil,entry,split]
  rfl

theorem ageEq : age xs=elapsed program (raw xs true) (index xs) := by
  rw [fixed,elapsed,generated]
  rfl

theorem arrival : launch 0 (raw xs true)+age xs=
    launch (Duel.address (size xs)) (payload xs true) := by
  have a := (Focus.Path.reaches (valid xs true)).2
  rw [generated] at a
  rw [ageEq]
  exact a

theorem bound : (gate xs (age xs)).ticks≤Duel.budget (size xs) := by
  change (seed program).P*age xs≤_
  rw [ageEq,Duel.budget,←length xs true]
  exact Couple.bounded target (raw xs true) (index xs) (deadline (raw xs true).length+3) (by rw [length];dsimp [index,deadline];omega)

theorem phase :
    (gate xs (age xs)).sample (entry xs false)=(!Duel.sense (size xs)) ∧
    (gate xs (age xs)).sample (entry xs true)=Duel.sense (size xs) := by
  have h := arrival xs
  rw [difference] at h
  rw [entry,entry,difference]
  exact Tuned.separation (size xs) (launch 0 (raw xs false)) (age xs) _ h

theorem receives : (gate xs (age xs)).answer (entry xs b)=b := by
  have h := ((gate xs (age xs)).letter (entry xs true) (arrival xs)).mpr rfl
  rw [Gate.answer,(phase xs).2,beq_iff_eq] at h
  rw [Gate.answer,←h]
  cases b
  · rw [(phase xs).1]
    simp
  rw [(phase xs).2]
  simp

theorem parse (i : Nat) (y : Bits) :
    let c := clock xs (age xs) b
    c.parse (c.row (age xs)) (3*i) y=true ↔
      b=true ∧ i=index xs ∧ y=payload xs true := by
  dsimp only
  have e : raw xs b=raw xs true ↔ b=true := by
    constructor
    · intro h
      rw [←flag xs b,h,flag]
    rintro rfl
    rfl
  rw [←e]
  apply (clock xs (age xs) b).isolated (w:=raw xs b) (j:=index xs) rfl (arrival xs)
  · rw [length];unfold index;omega
  rw [length];unfold index;omega

theorem detects :
    detector.eventually ((code age).row (raw xs b)) ↔ Reaches (CTS.initial program (raw xs b)) := by
  rw [encoded,choice,receives,source]

theorem intervention :
    detector.eventually (edit xs (age xs) b) ↔ charge xs≠0 ∨ b=false := by
  rw [swapped,receives]

theorem observer :
    let c := clock xs (age xs) b
    detector.eventually c.x ↔ ∃ k,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 k 0 := by
  dsimp only
  rw [(contact xs (age xs) b).1,←encoded xs b age,detects]
  exact (clock xs (age xs) b).rawObserver (p:=target) (loaded xs (age xs) b) rfl

end Rule30.SparseTag.Books
