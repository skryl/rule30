import Rule30.SelectorInput

/-!
Exact addresses of the input cells. Each listed table bit has
one site in its own term. All copies of the address remain separate
from these data sites. There are no other data sites.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def route (k i : Nat) : Option (Input k) :=
  if i<168 then none else taps (program k) (i-168)

theorem drawn (s : Tape) (i : Nat) :
    Wire (route k i) (fun v => steps (mount v (program k) s) 8 i) := layout _ _ i

theorem raw (f : Table k) (z : Address k) (s : Tape)
    {q : Input k} (e : route k i=some q) :
    seed f z s i=given f z q := by
  have h := drawn (k:=k) (Repeat.unscan (stack (base k)) s) i
  rw [e] at h
  exact h (given f z)

theorem background (f g : Table k) (z w : Address k) (s : Tape)
    (e : route k i=none) : seed f z s i=seed g w s i := by
  have h := drawn (k:=k) (Repeat.unscan (stack (base k)) s) i
  rw [e] at h
  exact h (given f z) (given g w)

def offset (k j : Nat) := lengthOf (k+1)*j+427
def dataSite (k j : Nat) := 168+offset k j

theorem clauseData (a b : Address k) (i : Nat) :
    testWires (clause a) i=some (.data b) ↔ i=427 ∧ a=b := by
  have e (u : List (Input k × Bool)) (h : ∀p∈u,∀q,p.1≠.data q) (j : Nat) :
      testWires u j≠some (.data b) := by
    induction u generalizing j with
    | nil => simp [testWires]
    | cons p u ih =>
      obtain ⟨q,l⟩ := p
      simp only [testWires]
      split
      · split
        · exact fun a => h _ List.mem_cons_self b (Option.some.inj a)
        simp
      exact ih (fun p hp => h _ (List.mem_cons_of_mem _ hp)) _
  rw [clause,testWires]
  split
  · simp [pin]
  apply iff_of_false _ (by omega)
  apply e
  intro p hp q
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hp
  simp

theorem data_slots (l : List (Address k)) (b : Address k) (i : Nat) :
    taps (l.map clause) i=some (.data b) ↔
    ∃j, l[j]?=some b ∧ i=offset k j := by
  have span0 : 427<588*(k+1) := by omega
  have size0 : 588*(k+1)<lengthOf (k+1) := by unfold lengthOf;omega
  have step (j : Nat) : offset k (j+1)=lengthOf (k+1)+offset k j := by
    rw [offset,offset,Nat.mul_succ];omega
  induction l generalizing i with
  | nil => simp [taps]
  | cons a l ih =>
    rw [List.map_cons,taps,arity]
    constructor
    · intro h
      by_cases m : i<588*(k+1)
      · rw [if_pos m,clauseData] at h
        exact ⟨0,by simp [h.2],by simpa [offset] using h.1⟩
      rw [if_neg m] at h
      split at h
      · contradiction
      obtain ⟨j,hj,e⟩ := (ih _).mp h
      exact ⟨j+1,by simpa,by rw [step];omega⟩
    · rintro ⟨j,hj,rfl⟩
      cases j with
      | zero =>
        have e : offset k 0=427 := by simp [offset]
        rw [e,if_pos span0,clauseData]
        exact ⟨rfl,Option.some.inj hj⟩
      | succ j =>
        rw [step,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
        exact (ih _).mpr ⟨j,hj,rfl⟩

theorem data_iff (a : Address k) (i : Nat) :
    route k i=some (.data a) ↔ ∃j,(addresses k)[j]?=some a ∧ i=dataSite k j := by
  rw [route]
  split
  · apply iff_of_false (by simp)
    rintro ⟨j,_,rfl⟩
    unfold dataSite at *
    omega
  rw [program,data_slots]
  constructor
  · rintro ⟨j,h,e⟩
    exact ⟨j,h,by unfold dataSite;omega⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨j,h,by simp [dataSite,Nat.add_sub_cancel_left]⟩

end Rule30.Selector
