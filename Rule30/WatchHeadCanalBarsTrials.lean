import Rule30.WatchHeadCanalBarsSelect

/-! Each interior trial uses a literal left and right writer.
The selected right operand reads the terminator instead. All
wire choices are fixed by length and total active bars alone. -/
namespace Rule30.SparseTag.Square.Bars
open Pivot (missing closedEq endBit openLow agree closedHigh leftValue domain)
open Octet (slot)
open Cable.Duplex (Pair Program valid)
set_option maxRecDepth 4500

def chosenWire (n : Nat) (xs : Bits) := selected n xs.length (highs xs)
def control (n : Nat) (xs : Bits) := missing n (chosenWire n xs)
def valueAt (n : Nat) (xs w : Bits) := signal n xs.length (highs xs) w
def partner (n : Nat) (xs w : Bits) (j : Nat) :=
  if j=chosenWire n xs then endBit n w else slot w (right n+j)
def pair (n : Nat) (xs w : Bits) (k : Nat) : Pair :=
  if 0<k ∧ k≤n then (probeBit n w (k-1),partner n xs w (k-1)) else (true,true)
def trials (n : Nat) (xs w : Bits) : Program :=
  List.ofFn fun k : Fin (count n xs) => pair n xs w k.val
def afterBits (n : Nat) (xs : Bits) (i : Nat) := repeatHigh (count n xs-(i+1))

variable (n : Nat) (xs w : Bits) (i : Nat)

theorem validControl : domain n (control n xs) :=
  .inr ⟨_,(low n xs.length (highs xs)).1,rfl⟩

theorem usual (p : promised n w) (k : Nat) : pair n xs w k=Square.pair n w k := by
  rw [pair,Square.pair]
  split
  · rw [partner,closedHigh n w p,rightAt n p _ (by omega),ite_self]
  rfl

theorem rightValue (j : Nat) (l : j<n) :
    partner n xs (missing n i) j=decide (j≠chosenWire n xs) := by
  have a := sideVolume n
  have r : 14*(right n+j)+7<size n-14 := by
    unfold size right
    unfold side at a;omega
  rw [partner,openLow,slot,agree n i _ r,←slot]
  have p : promised n (Pivot.closedWord n i) := by
    rw [closedEq]
    split
    · rename_i l
      exact .inr ⟨i,l,false,rfl⟩
    exact .inl rfl
  rw [rightAt n p j l]
  by_cases a : j=chosenWire n xs <;> simp [a]

theorem rewire (j : Nat) (l : j<n) : pair n xs (missing n i) (j+1)=
    (decide (j≠i),decide (j≠chosenWire n xs)) := by
  rw [pair,if_pos (by omega),Nat.add_sub_cancel,leftValue n i j l,rightValue n xs i j l]

theorem length : (trials n xs w).length=count n xs := List.length_ofFn
theorem delayed (l : i<n) : i+1<count n xs := by have := enough n xs;omega

theorem selectedPass : valid (trials n xs (control n xs))=true := by
  rw [valid,List.all_eq_true]
  intro p h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  unfold pair control
  split
  · rw [leftValue _ _ _ (by omega),rightValue _ _ _ _ (by omega)]
    simp
  rfl

theorem only (l : i≤n) : valid (trials n xs (missing n i))=true ↔ i=chosenWire n xs := by
  constructor
  · intro h
    rw [valid,List.all_eq_true] at h
    have f (j : Nat) (a : j<n) : decide (j≠i)=decide (j≠chosenWire n xs) := by
      have g := h _ (List.mem_ofFn.mpr ⟨⟨j+1,delayed n xs j a⟩,rfl⟩)
      dsimp only at g
      rw [rewire n xs i j a] at g
      exact beq_iff_eq.mp g
    have z : chosenWire n xs≤n := (low n xs.length (highs xs)).1
    by_cases p : i<n
    · have g := f i p
      simp at g;exact g
    by_cases q : chosenWire n xs<n
    · have g := f _ q
      simp at g;omega
    omega
  rintro rfl
  exact selectedPass n xs

theorem atTrial (l : i<count n xs) :
    (trials n xs w)[i]'(by rw [length];exact l)=pair n xs w i := List.getElem_ofFn _

private theorem part (L i : Nat) (v : Nat → Pair) {p : Pair} (l : i<L)
    (h : ∀k,v k=if k=i then p else (true,true)) :
    (List.ofFn fun j : Fin L => v j.val)=repeatHigh i++p::repeatHigh (L-(i+1)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,long,List.length_cons,long];omega
  intro j a b
  rw [List.length_ofFn] at a
  simp only [List.getElem_ofFn,h]
  by_cases e : j<i
  · rw [List.getElem_append_left (by rw [long];exact e),if_neg (by omega)]
    simp only [repeatHigh,List.getElem_replicate]
  rw [List.getElem_append_right (by rw [long];omega)]
  by_cases q : j=i
  · subst j;simp only [long,Nat.sub_self,List.getElem_cons_zero,if_true]
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i≠0 by omega)
  simp only [long,r,List.getElem_cons_succ,if_neg q]
  simp only [repeatHigh,List.getElem_replicate]

theorem cutting {p : Pair} (l : i<count n xs)
    (h : ∀k,pair n xs w k=if k=i then p else (true,true)) :
    trials n xs w=repeatHigh i++p::afterBits n xs i :=
  part (count n xs) i (pair n xs w) l h

theorem positivePairs (l : i<count n xs) :
    trials n xs (intact n)=repeatHigh i++(true,true)::afterBits n xs i :=
  cutting n xs _ i l (fun k => by rw [usual n xs _ (.inl rfl),diagonal,ite_self])

theorem negativePairs (z : Bool) (h : i<n) :
    trials n xs (defect n i z)=repeatHigh (i+1)++(false,true)::afterBits n xs (i+1) := by
  apply cutting n xs _ _ (delayed n xs i h)
  intro k
  rw [usual n xs _ (.inr ⟨i,h,z,rfl⟩),pointwise n i z h]
  by_cases e : k=i+1 <;> simp [e]

theorem answer (p : Pair) :
    valid (repeatHigh i++p::afterBits n xs i)=(p.1 == p.2) := by
  have v : valid (afterBits n xs i)=true := ok _
  have u := ok i
  unfold valid at *
  rw [List.all_append,List.all_cons,u,v,Bool.true_and,Bool.and_true]

theorem accept : valid (trials n xs (intact n))=true := by
  rw [positivePairs n xs 0 (by have := enough n xs;omega),answer];rfl

theorem reject (z : Bool) (h : i<n) : valid (trials n xs (defect n i z))=false := by
  rw [negativePairs n xs i z h,answer];rfl

theorem accepted (p : domain n w) :
    valid (trials n xs w)=true ↔ w=intact n ∨ w=control n xs := by
  constructor
  · intro u
    rcases p with (e|⟨j,l,z,rfl⟩)|⟨j,l,rfl⟩
    · exact .inl e
    · rw [reject n xs j z l] at u;cases u
    exact .inr (congrArg _ ((only n xs j l).mp u))
  rintro (rfl|rfl)
  · exact accept n xs
  exact selectedPass n xs

theorem trigger (p : domain n w) :
    (valueAt n xs w && valid (trials n xs w))=true ↔ w=intact n := by
  rw [Bool.and_eq_true,accepted n xs w p]
  constructor
  · rintro ⟨v,e|rfl⟩
    · exact e
    exact False.elim (Bool.false_ne_true ((low n xs.length (highs xs)).2.symm.trans v))
  rintro rfl
  exact ⟨high ..,.inl rfl⟩

end Rule30.SparseTag.Square.Bars
