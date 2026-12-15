import Rule30.CompassBellCrestTrainSimulation

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile
open Swap (lift extent join act)
open Register (detector)

def stride (a : Input) (i : Nat) := 2*count a.h i+rank a i+1
def used (a : Input) (i : Nat) := past a i++List.replicate (stride a i) Buffer.pass
def rest (a : Input) (i : Nat) := (plan a).drop (slots a i+1)

variable {a : Input} {i j : Nat} {rs : List Buffer.Command}

theorem usedCount (a : Input) (i : Nat) : (used a i).length=slots a i+1 := by
  rw [used,List.length_append,pastSize,List.length_replicate,slots,stride];omega

theorem split (a : Input) (l : i≤a.h) : ∃ v, plan a=past a i++v := by
  have g {j : Nat} (u : i≤j) : ∃ v,past a j=past a i++v := by
    induction j with
    | zero => exact ⟨[],by rw [show i=0 by omega,List.append_nil]⟩
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le u with x|x
      · obtain ⟨v,e⟩ := ih (by omega)
        rw [recurrence,e,List.append_assoc];exact ⟨_,rfl⟩
      exact ⟨[],by rw [x,List.append_nil]⟩
  obtain ⟨v,e⟩ := g l
  rw [plan,e,List.append_assoc]
  exact ⟨_,rfl⟩

theorem layout (l : i<a.h) : plan a=used a i++rest a i := by
  obtain ⟨v,g⟩ := split a (show i+1≤a.h from l)
  have q : span a.h i-1=stride a i+(span a.h i-1-stride a i) := by
    have := within a i
    unfold span stride;omega
  have d (n k : Nat) : List.replicate (n+k) Buffer.pass=
      List.replicate n Buffer.pass++List.replicate k Buffer.pass := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add,List.replicate_succ,List.replicate_succ (n:=n),ih,List.cons_append]
  rw [recurrence,q,d] at g
  have z : ∃ v, plan a=used a i++v := by
    simp only [List.append_assoc] at g
    rw [←List.append_assoc] at g
    exact ⟨_,g⟩
  obtain ⟨_,t⟩ := z
  rw [rest,←usedCount,t,List.drop_left]

theorem tail {i : Nat} {rs : List Buffer.Command}
    (l : i≤a.h) (g : plan a=past a i++rs) (e : Bool) :
    Buffer.applyAll e rs=true ↔ up a i<down a i+e.toNat := by
  by_cases k : i=a.h
  · subst i
    have z : rs=[instruction a a.h] := List.append_cancel_left g.symm
    rw [z];exact last a e
  obtain ⟨v,p⟩ := split a (show i+1≤a.h by omega)
  have t := p
  rw [recurrence,List.append_assoc] at t
  have z := List.append_cancel_left (g.symm.trans t)
  rw [z,Buffer.append,Buffer.append,Buffer.unchanged]
  exact (tail (by omega) p ((instruction a i).next e)).trans (shift a i e)
termination_by a.h-i

theorem remain (l : i<a.h) (e : Bool) :
    Turn.applyAll e (lift (rest a i))=true ↔ up a i<down a i+e.toNat := by
  have q := layout l
  rw [used,List.append_assoc] at q
  have z := tail (Nat.le_of_lt l) q e
  rw [Buffer.append,Buffer.unchanged] at z
  rw [act];exact z

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
