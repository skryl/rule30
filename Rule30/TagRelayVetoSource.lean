import Rule30.QueueVeto
import Rule30.TagRelayHeadSource

/-! The two candidate phase-zero bits vary independently. The exchange
used by QueueVeto is the subfamily a=(!b). -/
namespace Rule30.TagRelay.Veto
open Rotor.Front.Pair.Compass hiding after gap
open Pulse (Word)
open Siren (after)
open QueueVeto

def spare (r s : Nat) := place (r+s+1)
def done (r s : Nat) := trial r s+1
def seed (r s : Nat) (a b : Bool) :=
  pre++gap r++firstBit a++gap s++tailBit b
def beginAt (r s : Nat) (a b : Bool) := Start (seed r s a b)
def head (u : State) := Head.showHead u.tape
def raw (r s : Nat) (k : Nat) := (seed r s false false)[k]?.getD false
def batch4 (a b : Bool) : Word :=
  [false,false,false]++(if a then [true] else [])++[false]++
    (if b then [true] else [])++live
def short (a b : Bool) := after (Start (batch4 a b)) 4
def survivor (a b : Bool) := CTS.next (short a b)
def alert (a b : Bool) := !a && b

variable {r s k : Nat} {a b : Bool}

theorem exchange (r s : Nat) (b : Bool) : beginAt r s (!b) b=start r s b := rfl

theorem bounds (r s : Nat) : place r<spare r s ∧ spare r s+5=size r s := by
  unfold spare place size
  omega

theorem width (r s : Nat) (a b : Bool) : (seed r s a b).length=size r s := by
  simp [seed,pre,firstBit,tailBit,gap,row,size];omega

theorem split (r s : Nat) (a b : Bool) :
    seed r s a b=left r++a::(middle s++b::right) := by
  simp [seed,left,middle,right,tailBit,firstBit,row,List.append_assoc]

private theorem first (w : Word) (k : Nat) (l : k<w.length) :
    (after (Start w) k).tape.head?=w[k]? := by
  have e (n : Nat) (u : n≤k) : ∃v,(after (Start w) n).tape=w.drop n++v := by
    induction n with
    | zero => exact ⟨[],by simp [after,iterateSource,Start,CTS.initial]⟩
    | succ n ih =>
      obtain ⟨v,h⟩ := ih (by omega)
      rw [List.drop_eq_getElem_cons (show n<w.length by omega),List.cons_append] at h
      rw [Siren.add]
      change ∃v,(CTS.next _).tape=_
      rw [CTS.next,h]
      cases w[n]'(by omega) <;> simp [List.append_assoc]
  obtain ⟨v,h⟩ := e k (by omega)
  rw [h,List.drop_eq_getElem_cons l,List.cons_append,List.getElem?_eq_getElem l]
  rfl

theorem actual (r s : Nat) (a b : Bool) (l : k<size r s) :
    head (after (beginAt r s a b) k)=
      if k=place r then a else if k=spare r s then b else raw r s k := by
  have e : (left r).length=place r := by simp [left,place,pre,gap,firstBit,row];omega
  have y : spare r s=place r+1+(middle s).length := by simp [spare,place,middle,gap];omega
  rw [head,Head.showHead,beginAt,first _ _ (by rw [width];omega),raw,split,split]
  by_cases h : k<place r
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
      if_neg (by omega),if_neg (by omega)]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),e]
  by_cases a : k=place r
  · subst k;rw [Nat.sub_self,if_pos rfl];rfl
  rw [if_neg a,show k-place r=k-place r-1+1 by omega,
    List.getElem?_cons_succ,List.getElem?_cons_succ]
  by_cases h : k<spare r s
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),if_neg (by omega)]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  by_cases b : k=spare r s
  · rw [if_pos b,show k-place r-1-(middle s).length=0 by omega];rfl
  rw [if_neg b,show k-place r-1-(middle s).length=k-spare r s-1+1 by omega,
    List.getElem?_cons_succ,List.getElem?_cons_succ]

theorem passed (r s : Nat) (a b : Bool) :
    Walk (beginAt r s a b) (size r s) (Start (batch4 a b)) := by
  have x : Pass (firstBit a) (output a true false) := block a true false
  have y : Pass (tailBit b) (output b false true) := block b false true
  have h := (((prepass.join (gaps r)).join x).join (gaps s)).join y
  rw [←width r s a b]
  cases a <;> cases b <;> exact h.end

theorem before (r s : Nat) (a b : Bool) :
    Walk (beginAt r s a b) (trial r s) (short a b) := by
  apply (passed r s a b).join
  refine ⟨rfl,?_⟩
  intro i l
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> unfold Plan.Target.marked <;> decide

theorem near (r s : Nat) (a b : Bool) (l : k<size r s+4) (u : size r s≤k) :
    head (after (beginAt r s a b) k)=if k=size r s+3 then a else false := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
  simp only [Siren.add,(passed _ _ _ _).done,show (size r s+i=size r s+3) ↔ i=3 by omega]
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> rfl

theorem atTest (a b : Bool) :
    head (short a b)=alert a b ∧ (p.marked (short a b) ↔ alert a b=true) := by
  cases a <;> cases b <;> unfold Plan.Target.marked <;> decide

theorem resumed (r s : Nat) (a b : Bool) :
    after (beginAt r s a b) (done r s)=survivor a b := by
  rw [done,Siren.add,(before _ _ _ _).done];rfl

theorem sameQueue (r s : Nat) (b : Bool) :
    after (start r s b) (done r s)=Start live := by
  rw [←exchange,resumed]
  cases b <;> rfl

def slot (n : Nat) := if n<10 then n else 10+n%5

theorem slot_lt (n : Nat) : slot n<15 := by unfold slot;split <;> omega

theorem loops (a b : Bool) (n : Nat) :
    after (survivor a b) n=after (survivor a b) (slot n) := by
  by_cases l : n<10
  · rw [slot,if_pos l]
  have e : after (survivor a b) 15=after (survivor a b) 10 := by cases a <;> cases b <;> rfl
  have h (k : Nat) : after (survivor a b) (10+5*k)=after (survivor a b) 10 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Siren.add _ (10+5*k),ih,←Siren.add]
      exact e
  conv => lhs;rw [show n=10+5*((n-10)/5)+n%5 by omega,Siren.add,h,←Siren.add]
  rw [slot,if_neg l]

theorem detected (r s : Nat) (a b : Bool) (k : Nat) :
    p.marked (after (beginAt r s a b) k) ↔ k=trial r s ∧ alert a b=true := by
  rcases Nat.lt_trichotomy k (trial r s) with l|rfl|l
  · simp [(before _ _ _ _).earlier _ l,show k≠trial r s by omega]
  · rw [(before _ _ _ _).done,(atTest a b).2,and_iff_right rfl]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show done r s≤k by unfold done;omega)
  rw [Siren.add,resumed,loops]
  have e : ∀a b : Bool,∀i : Fin 15,¬p.marked (after (survivor a b) i.val) := by
    unfold Plan.Target.marked;decide +kernel
  exact iff_of_false (e a b ⟨_,slot_lt j⟩) (fun h => by unfold done at h;omega)

end Rule30.TagRelay.Veto
