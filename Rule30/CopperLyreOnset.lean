import Rule30.CopperLyreCopies

/-! The actual first flagged head. No clean input letter is a flag and every original symbol is removed before that head. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

open CTS (Program Config initial next)
open Queue.Flare.Focus.Path (plus)

variable {w u : Word} {j i n : Nat}

theorem casesWord (w : Word) : w=zeros w.length ∨ ∃j u,w=zeros j++true::u := by
  induction w with
  | nil => exact .inl rfl
  | cons b w ih =>
    cases b
    · rcases ih with h|⟨j,u,e⟩
      · exact .inl (by rw [List.length_cons,zerosStep]; exact congrArg _ h)
      exact .inr ⟨j+1,u,by rw [zerosStep,List.cons_append,e]⟩
    exact .inr ⟨0,w,rfl⟩

theorem cutZeros (l : i<j) (u : Word) :
    ∃v,zeros j++u=zeros i++false::v := by
  have h : zeros j=zeros i++zeros (j-i) := by
    rw [zeros,zeros,zeros,List.replicate_append_replicate,show i+(j-i)=j by omega]
  rw [h,show j-i=j-i-1+1 by omega,zerosStep,List.append_assoc,List.cons_append]
  exact ⟨_,rfl⟩

theorem before (e : w=zeros j++true::u) (l : i<j) :
    Head w (w.length+i) low ∧ Head w (2*w.length+i) low := by
  obtain ⟨v,h⟩ := cutZeros l (true::u)
  have a := front i (false::v)
  rw [←h,←e,show children (false::v)=low++children v from rfl,
    show grandchildren (false::v)=low++grandchildren v from rfl,
    List.append_assoc,List.append_assoc] at a
  exact ⟨⟨_,a.1⟩,⟨_,a.2⟩⟩

theorem incompatible (b : Bool) (h : Head w i (letter b)) : ¬Mark w i := by
  obtain ⟨v,c⟩ := h
  rintro ⟨u,d⟩
  have z := congrArg CTS.Config.tape (c.symm.trans d)
  cases b <;> simp [CTS.initial,letter,flag,low,high] at z

theorem original (l : i<w.length) : ∃b,Head w i (letter b) := by
  have d : (w.take i).length=i := List.length_take.trans (Nat.min_eq_left (by omega))
  have h : w=w.take i++w[i]::w.drop (i+1) := by
    rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  have a := sweep (w.take i) (input (w[i]::w.drop (i+1)))
  rw [show input (w.take i)++input (w[i]::w.drop (i+1))=input w by
    unfold input;rw [←List.flatMap_append,←h],d,
    show input (w[i]::w.drop (i+1))=letter w[i]++input (w.drop (i+1)) from rfl,
    List.append_assoc] at a
  exact ⟨_,_,a⟩

theorem onset (e : w=zeros j++true::u) :
    Mark w (w.length+j) ∧ (∀i<w.length+j,¬Mark w i) := by
  obtain ⟨v,h,_⟩ := parent e
  refine ⟨⟨v,h⟩,?_⟩
  intro i l
  by_cases g : i<w.length
  · obtain ⟨b,r⟩ := original g
    exact incompatible b r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
  exact incompatible false (before e (i:=k) (by omega)).1

theorem rightLow (n : Nat) : rowOf (n+1)=rowOf n++low := by
  have h : zeros (n+1)=zeros n++[false] := List.replicate_succ'
  rw [rowOf,h,input,List.flatMap_append]
  rfl

theorem steady (n i : Nat) : source (zeros n) i=initial table (rowOf n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [source,split _ _ _ _ ih]
    cases n with
    | zero => rfl
    | succ n =>
      have h : rowOf (n+1)=low++rowOf n := by rw [rowOf,zerosStep];rfl
      rw [h,lowStep,←rightLow,h]

theorem absent (n i : Nat) : ¬Mark (zeros n) i := by
  cases n with
  | zero =>
    rintro ⟨u,h⟩
    rw [steady] at h
    have g := congrArg CTS.Config.tape h
    cases g
  | succ n =>
    apply incompatible false
    refine ⟨rowOf n,?_⟩
    rw [steady,rowOf,zerosStep];rfl

end Rule30.Copper.Lyre
