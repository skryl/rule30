import Rule30.DoubleRelayBobbinTrackTimingPattern

/-! At a high inside the second generation the front is a suffix of
one intermediate record. Only complete X-records may already have
been appended at the back. In the first generation no high occurs
at phase six. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Weave (Script middle record slot)
set_option Elab.async false
set_option maxRecDepth 2048

theorem cut {p : CTS.Program} (c : CTS.Config p) (i : Nat) (l : i<c.tape.length) :
    (iterateSource CTS.next c i).phase=Code.shift c.phase i ∧
    (iterateSource CTS.next c i).tape.head?=c.tape[i]? := by
  rcases c with ⟨j,w⟩
  change i<w.length at l
  have a := Code.passBy (p:=p) j (w.take i) (w.drop i)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (Nat.le_of_lt l)] at a
  rw [a]
  refine ⟨rfl,?_⟩
  change (w.drop i ++ _).head?=w[i]?
  rw [List.head?_append,List.head?_drop,List.getElem?_eq_getElem l]
  rfl

private theorem letter_high (w : Word) (i : Nat) (a : (Weave.input w)[i]?=some true) :
    i%8≤1 := by
  induction w generalizing i with
  | nil => simp [Weave.input] at a
  | cons x w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input] at a
    have l : (Weave.letter x).length=8 := by cases x <;> rfl
    by_cases b : i<(Weave.letter x).length
    · rw [List.getElem?_append_left b] at a
      have e : ∀x (j : Fin (Weave.letter x).length),
          (Weave.letter x)[j.val]?=some true → j.val%8≤1 := by decide
      exact e x ⟨i,b⟩ a
    rw [List.getElem?_append_right (Nat.le_of_not_lt b),l] at a
    have d := ih _ a
    omega

private theorem record_high (s : Script) (i : Nat) (a : (middle s)[i]?=some true) :
    ∃u b v, s=u++some b::v ∧ i=(middle u).length+(2+b.toNat) := by
  induction s generalizing i with
  | nil => simp [middle] at a
  | cons x s ih =>
    rw [middle,List.flatMap_cons,←middle] at a
    by_cases b : i<(record x).length
    · rw [List.getElem?_append_left b] at a
      have e : ∀x (j : Fin (record x).length),
          (record x)[j.val]?=some true → ∃b : Bool,x=some b ∧ j.val=2+b.toNat := by
        intro y
        cases y with
        | none => decide
        | some b => cases b <;> decide
      obtain ⟨c,rfl,d⟩ := e x ⟨i,b⟩ a
      exact ⟨[],c,s,rfl,d.trans (Nat.zero_add _).symm⟩
    rw [List.getElem?_append_right (Nat.le_of_not_lt b)] at a
    obtain ⟨u,c,v,rfl,d⟩ := ih _ a
    refine ⟨x::u,c,v,rfl,?_⟩
    rw [middle,List.flatMap_cons,List.length_append,←middle]
    omega

theorem first_low_mod (c : Weave.Table) (s : Weave.State) (i : Nat) (l : i<8*s.2.length)
    (ph : (iterateSource CTS.next (Weave.start c s) i).phase.val%4=2) :
    (iterateSource CTS.next (Weave.start c s) i).tape.head?≠some true := by
  have a := cut (Weave.start c s) i (by change i<(Weave.input s.2).length;rwa [Weave.length])
  rw [a.1] at ph
  change ((slot s.1).val+i)%8%4=2 at ph
  rw [a.2]
  intro b
  have d := letter_high s.2 i b
  cases e : s.1 <;> rw [e] at ph <;> simp [slot] at ph <;> omega

theorem first_low (c : Weave.Table) (s : Weave.State) (i : Nat) (l : i<8*s.2.length)
    (ph : (iterateSource CTS.next (Weave.start c s) i).phase.val=6) :
    (iterateSource CTS.next (Weave.start c s) i).tape.head?≠some true :=
  first_low_mod c s i l (by rw [ph])

private theorem no_write {p : CTS.Program} (j : Code.Position p) (n : Nat) :
    Code.emit j (List.replicate n false)=[] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Code.emit];exact ih _

theorem second_high (c : Weave.Table) (p : Bool) (s : Script) (i : Nat)
    (l : i<(middle s).length)
    (g : (iterateSource CTS.next (Weave.pivot c p s) i).tape.head?=some true) :
    ∃ b : Bool, ∃ v w,(iterateSource CTS.next (Weave.pivot c p s) i).tape =
      true::(List.replicate (5-b.toNat) false ++ middle v ++ Weave.input w) := by
  rw [(cut _ _ l).2] at g
  obtain ⟨u,b,v,rfl,d⟩ := record_high s i g
  let x := middle u ++ List.replicate (2+b.toNat) false
  let y := true::(List.replicate (5-b.toNat) false ++ middle v)
  have e : middle (u++some b::v)=x++y := by
    unfold x y
    rw [middle,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    cases b <;> rfl
  have h := Code.passBy (p:=Weave.program c) (slot p) x y
  rw [←e,show x.length=i by rw [List.length_append,List.length_replicate];exact d.symm,
      show (⟨slot p,middle _⟩ : CTS.Config (Weave.program c))=
        Weave.pivot c p (u++some b::v) from rfl] at h
  rw [h]
  refine ⟨b,v,(Weave.scan c p u).2,?_⟩
  change y++Code.emit (p:=Weave.program c) (slot p) x=_
  rw [show x=middle u ++ _ by rfl,Eight.emit.append,no_write,List.append_nil,
      (Weave.scanned c p u).2]
  simp only [y,List.cons_append,List.append_assoc]

end Rule30.DoubleRelay.Bobbin.Track.Timing
