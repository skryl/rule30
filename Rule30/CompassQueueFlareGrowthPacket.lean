import Rule30.CompassQueueFlareGrowthTokens

/-! One transition for each packet, with the literal earlier
phase-three checks included. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)
open CTS (next)

def even (r : Bool) := if r then 2 else 0
def odd (r : Bool) := if r then 3 else 1
def spawn (r a : Bool) : Word :=
  if a then (if r then [true] else [true,true]) else (if r then [] else [false])

def Even (r : Bool) (v : Word) := Quiet (row (even r) (flat v))
def Odd (r : Bool) (v : Word) := Quiet (row (odd r) (flat v))

theorem consume (r a : Bool) (v : Word) :
    Even r (a::v) ↔ (r=false ∨ a=true) ∧ Even (r ^^ a) (v++spawn r a) := by
  rw [Even,flat,pass,Even,flatAppend]
  cases r <;> cases a <;>
    simp [even,packet,flag,out,Seen,packets,picked,spawn,row,flat]

theorem skip (r a : Bool) (v : Word) :
    Odd r (a::v) ↔ a=false ∧ Odd r (v++if r then [true] else []) := by
  rw [Odd,flat,pass,Odd,flatAppend]
  cases r <;> cases a <;>
    simp [odd,packet,flag,out,Seen,packets,picked,row,flat]

theorem cost (j : Nat) (w v : Word) (n : Nat) (a : ¬Seen 3 j w)
    (e : target.marked (iterateSource next (row j (w++v)) n)) :
    ∃ k,n=w.length+k ∧
      target.marked (iterateSource next (row (j+w.length) (v++flat (packets j w))) k) := by
  induction w generalizing j v n with
  | nil => exact ⟨n,by simp,by simpa [packets,flat] using e⟩
  | cons b w ih =>
    rw [Seen] at a
    rw [List.cons_append] at e
    cases n with
    | zero => exact False.elim (a (.inl ((first ..).mp e)))
    | succ n =>
      rw [iterateSource,nextRow,List.append_assoc] at e
      obtain ⟨k,h,g⟩ := ih _ _ n (fun f => a (.inr f)) e
      refine ⟨k,by rw [List.length_cons];omega,?_⟩
      rw [List.length_cons,packets,flatAppend,←List.append_assoc v,
        show j+(w.length+1)=j+1+w.length by omega]
      exact g

theorem before (r a : Bool) (u : r=false ∨ a=true) : ¬Seen 3 (even r) (packet a) := by
  cases r <;> cases a <;> simp_all [packet,even,flag,out,Seen]

theorem result (r a : Bool) (v : Word) :
    row (even r+(packet a).length) (flat v++flat (packets (even r) (packet a)))=
      row (even (r ^^ a)) (flat (v++spawn r a)) := by
  rw [flatAppend]
  cases r <;> cases a <;> rfl

theorem shorter (r a : Bool) (v : Word) (n : Nat) (u : r=false ∨ a=true)
    (h : target.marked (iterateSource next (row (even r) (flat (a::v))) n)) :
    ∃ k<n,target.marked
      (iterateSource next (row (even (r ^^ a)) (flat (v++spawn r a))) k) := by
  obtain ⟨k,s,g⟩ := cost _ _ (flat v) _ (before _ _ u) h
  rw [result] at g
  have z : 0<(packet a).length := by cases a <;> decide
  exact ⟨k,by omega,g⟩

theorem pureA (r : Bool) (v : Word) (g : false∉v) : Even r v := by
  rintro ⟨n,e⟩
  induction n using Nat.strongRecOn generalizing v r with
  | ind n ih =>
    cases v with
    | nil => exact vacant _ ⟨_,e⟩
    | cons a v =>
      have s : a=true := by cases a <;> simp_all
      obtain ⟨k,l,h⟩ := shorter r a v _ (.inr s) e
      exact ih k l _ _ (by cases r <;> simp_all [spawn]) h

theorem pureB (v : Word) (g : true∉v) : Even false v := by
  rintro ⟨n,e⟩
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    cases v with
    | nil => exact vacant _ ⟨_,e⟩
    | cons a v =>
      have s : a=false := by cases a <;> simp_all
      subst a
      obtain ⟨k,l,h⟩ := shorter false false v _ (.inl rfl) e
      exact ih k l _ (by simp_all [spawn]) h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
