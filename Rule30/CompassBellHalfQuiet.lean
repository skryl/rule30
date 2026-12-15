import Rule30.CompassBellHalfUnit

/-!
At phase 0 the unit rewrites are B → A and AA → B. A leading AB
visits the mark. The final unit uniquely identifies which rewrite
occurred, so the silent language can be reconstructed backwards.
At phase 3, a queue made entirely of B circulates forever.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open Queue.Half (hit target program tape pairs power)
open List (replicate)

private theorem joined (m n : Nat) : pairs m++pairs n=pairs (m+n) := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    rw [Nat.succ_add,pairs,pairs]
    exact congrArg (fun u => false::true::u) ih

private theorem bEnd (w : Bits) :
    CTS.next (CTS.next (CTS.next (CTS.next (⟨(3:Fin 4),expand (true::w)⟩ :
      CTS.Config program))))=⟨(3:Fin 4),expand (w++[true])⟩ := by
  rw [attach]
  simp [CTS.next,expand,write,program];apply Fin.ext;rfl

theorem circulates (n t : Nat) :
    ¬target.marked (iterateSource CTS.next (⟨(3:Fin 4),expand (replicate n true)⟩ :
      CTS.Config program) t) := by
  cases n with
  | zero => exact fun h => Queue.Half.blank _ ⟨t,h⟩
  | succ n =>
    rw [List.replicate_succ]
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases t with _|_|_|_|t
      · exact fun h => (by decide : (3:Fin 4)≠2) h.1
      · exact fun h => nomatch h.2
      · exact fun h => nomatch h.2
      · exact fun h => nomatch h.2
      rw [iterateSource,iterateSource,iterateSource,iterateSource,bEnd,
        ←List.replicate_succ',List.replicate_succ]
      exact ih _ (by omega)

theorem three (w : Bits) : marks 3 w ↔ false∈w := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro g
    have e : w=replicate w.length true := by
      clear a
      induction w with
      | nil => rfl
      | cons b w ih =>
        simp only [List.mem_cons,not_or] at g
        rw [List.length_cons,List.replicate_succ,show b=true by cases b with | true => rfl | false => exact False.elim (g.1 rfl)]
        exact congrArg (true::·) (ih g.2)
    rw [e] at a
    obtain ⟨t,h⟩ := a
    exact circulates _ _ h
  intro g
  obtain ⟨u,v,rfl⟩ := List.append_of_mem g
  clear g
  induction u generalizing v with
  | nil => exact threeA _
  | cons b u ih =>
    cases b with
    | false => exact threeA _
    | true =>
      rw [List.cons_append,threeB,List.append_assoc]
      exact ih _

inductive Quiet : Bits → Prop
  | nil : Quiet []
  | ba (i j : Nat) (p : power (i+j)) : Quiet (replicate i true++replicate j false)
  | ab (i j : Nat) (p : power (i+j)) : Quiet (replicate (2*i) false++replicate j true)

theorem Quiet.clear {w : Bits} (q : Quiet w) : ¬marks 0 w := by
  cases q with
  | nil => exact Queue.Half.blank _
  | ba i j p =>
    rw [marks,attach,right,left,Queue.Half.first,joined,Nat.add_comm j i]
    intro a
    have g := (Queue.Half.first (i+j) [])
    simp only [List.nil_append,List.append_nil] at g
    exact ((Queue.Half.source _).mp (g.mpr a)).2 p
  | ab i j p =>
    rw [marks,attach,left,right,Queue.Half.second,←Queue.Half.join,Nat.add_comm j i]
    exact fun a => ((Queue.Half.source _).mp a).2 p

private theorem tail {u v : Bits} {a b : Bool} (e : u++[a]=v++[b]) : u=v ∧ a=b := by
  have he := congrArg List.reverse e
  simpa [and_comm] using he

theorem beforeB {w : Bits} (f : Quiet (w++[false])) : Quiet (true::w) := by
  generalize e : w++[false]=u at f
  cases f with
  | nil => simp at e
  | ba i j p =>
    cases j with
    | zero =>
      cases i with
      | zero => simp at e
      | succ i =>
        rw [List.replicate_zero,List.append_nil,List.replicate_succ'] at e
        exact nomatch (tail e).2
    | succ j =>
      rw [List.replicate_succ',←List.append_assoc] at e
      obtain rfl := (tail e).1
      simpa only [List.replicate_succ,List.cons_append] using
        Quiet.ba (i+1) j (by rw [show i+1+j=i+(j+1) by omega];exact p)
  | ab i j p =>
    cases j with
    | succ j =>
      rw [List.replicate_succ',←List.append_assoc] at e
      exact nomatch (tail e).2
    | zero =>
      rw [List.replicate_zero,List.append_nil] at e
      have pi : 0<i := by obtain ⟨k,r⟩ := p;have := Nat.two_pow_pos k;omega
      rw [show 2*i=2*i-1+1 by omega,List.replicate_succ'] at e
      obtain rfl := (tail e).1
      exact Quiet.ba 1 (2*i-1) (by rw [show 1+(2*i-1)=2*i by omega,Queue.Half.doubled];exact p)

theorem beforeAA {w : Bits} (f : Quiet (w++[true])) : Quiet (false::false::w) := by
  generalize e : w++[true]=u at f
  cases f with
  | nil => simp at e
  | ba i j p =>
    cases j with
    | succ j =>
      rw [List.replicate_succ',←List.append_assoc] at e
      exact nomatch (tail e).2
    | zero =>
      cases i with
      | zero => simp at e
      | succ i =>
        rw [List.replicate_zero,List.append_nil,List.replicate_succ'] at e
        obtain rfl := (tail e).1
        exact Quiet.ab 1 i (by rw [Nat.add_comm];exact p)
  | ab i j p =>
    cases j with
    | zero =>
      rw [List.replicate_zero,List.append_nil] at e
      cases i with
      | zero => simp at e
      | succ i =>
        rw [Nat.mul_succ,List.replicate_succ'] at e
        exact nomatch (tail e).2
    | succ j =>
      rw [List.replicate_succ',←List.append_assoc] at e
      obtain rfl := (tail e).1
      have a := Quiet.ab (i+1) j (by rw [show i+1+j=i+(j+1) by omega];exact p)
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at a
      exact a

def weight : Bits → Nat
  | [] => 0
  | true::w => weight w+3
  | false::w => weight w+2

theorem addWeight (u v : Bits) : weight (u++v)=weight u+weight v := by
  induction u with
  | nil => simp [weight]
  | cons b u ih => cases b <;> rw [List.cons_append,weight,ih,weight] <;> omega

theorem quiet (w : Bits) : ¬marks 0 w ↔ Quiet w := by
  refine ⟨?_,Quiet.clear⟩
  intro h
  induction e : weight w using Nat.strongRecOn generalizing w with
  | ind k ih =>
    rcases w with _|⟨_|_,w⟩
    · exact .nil
    · rcases w with _|⟨_|_,w⟩
      · exact .ba 0 1 ⟨0,rfl⟩
      · rw [pair] at h
        exact beforeAA (ih (weight (w++[true])) (by rw [←e,addWeight];simp [weight]) _ h rfl)
      exact False.elim (h (conflict _))
    rw [block] at h
    exact beforeB (ih (weight (w++[false])) (by rw [←e,addWeight];simp [weight]) _ h rfl)

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
