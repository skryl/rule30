import Rule30.WatchHeadCanalSquareScan

/-! One fixed right-hand operand can be wired to the terminator
instead of the right arm. This choice uses only the length. -/
namespace Rule30.SparseTag.Square.Pivot
open Octet (slot hole)
open Cable.Duplex (Pair Program valid)

def endBit (n : Nat) (w : Bits) := w[size n-14+10]?.getD false
def partner (n : Nat) (w : Bits) (j : Nat) :=
  if j=selected n then endBit n w else slot w (right n+j)
def pair (n : Nat) (w : Bits) (k : Nat) : Pair :=
  if 0<k ∧ k≤n then (probeBit n w (k-1),partner n w (k-1)) else (true,true)
def trials (n : Nat) (w : Bits) : Program :=
  List.ofFn fun k : Fin (count n) => pair n w k.val

variable (n i : Nat) (w : Bits)

theorem endAt (x y : Bits) (l : x.length=size n-14) :
    endBit n (x++y)=y[10]?.getD false := by
  rw [endBit,List.getElem?_append_right (by omega),l,Nat.add_sub_cancel_left]

theorem closedHigh (p : promised n w) : endBit n w=true := by
  have e (x : Bits) (h : w=x++frame none) : endBit n w=true := by
    have a := formed n p
    rw [h,List.length_append,show (frame none).length=14 from rfl] at a
    rw [h,endAt n x _ (by omega)];rfl
  rcases p with rfl|⟨i,_,z,rfl⟩
  · rw [intact,tail,←List.append_assoc,←List.append_assoc] at e ⊢
    exact e _ rfl
  simp only [defect,tail,←List.append_assoc] at e ⊢
  exact e _ rfl

theorem openLow : endBit n (missing n i)=false := by
  rw [missing,endAt _ _ _ (prefixLength ..)];rfl

theorem usual (p : promised n w) (k : Nat) : pair n w k=Square.pair n w k := by
  rw [pair,Square.pair]
  split
  · rename_i l
    rw [partner,closedHigh n w p,rightAt n p _ (by omega),ite_self]
  rfl

theorem same (p : promised n w) : trials n w=Square.trials n w := by
  unfold trials Square.trials
  exact congrArg List.ofFn (funext fun _ => usual n w p _)

theorem agree (j : Nat) (l : j<size n-14) : (missing n i)[j]?=(closedWord n i)[j]? := by
  have b := prefixLength n i
  rw [missing,closedWord,List.getElem?_append_left (by omega),
    List.getElem?_append_left (by omega)]

theorem gridBound (j : Nat) (l : j<n) : probeAt n j<size n-14 := by
  have a := sideVolume n
  have b := areaVolume n
  have c : j*area n≤volume n := by
    rw [volume,Nat.mul_comm (area n)]
    exact Nat.mul_le_mul_right _ (by unfold side;omega)
  have e := sidePos n
  rw [probeAt,offset,gridLength,along,along,writerLength,show (hole true).length=14 from rfl,
    Nat.mul_left_comm (side n) 42,←area,size]
  omega

theorem leftValue (j : Nat) (l : j<n) : probeBit n (missing n i) j=decide (j≠i) := by
  rw [probeBit,agree n i _ (gridBound n j l),←probeBit,closedEq]
  split
  · rename_i h
    exact leftDefect n i false h j l
  rw [leftIntact n j l,decide_eq_true (by omega)]

theorem rightValue (j : Nat) (l : j<n) : partner n (missing n i) j=decide (j≠selected n) := by
  have a := sideVolume n
  have r : 14*(right n+j)+7<size n-14 := by
    unfold size right
    unfold side at a;omega
  rw [partner,openLow,slot,agree n i _ r,←slot]
  have p : promised n (closedWord n i) := by
    rw [closedEq]
    split
    · rename_i h
      exact .inr ⟨i,h,false,rfl⟩
    exact .inl rfl
  rw [rightAt n p j l]
  by_cases a : j=selected n <;> simp [a]

theorem rewire (j : Nat) (l : j<n) : pair n (missing n i) (j+1)=
    (decide (j≠i),decide (j≠selected n)) := by
  rw [pair,if_pos (by omega),Nat.add_sub_cancel,leftValue n i j l,rightValue n i j l]

theorem fits : (trials n w).length=count n := List.length_ofFn

theorem selectedPass : valid (trials n (missing n (selected n)))=true := by
  rw [valid,List.all_eq_true]
  intro p h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  unfold pair
  split
  · rw [leftValue _ _ _ (by omega),rightValue _ _ _ (by omega)]
    simp
  rfl

theorem only (l : i≤n) : valid (trials n (missing n i))=true ↔ i=selected n := by
  constructor
  · intro h
    rw [valid,List.all_eq_true] at h
    have f (j : Nat) (a : j<n) : decide (j≠i)=decide (j≠selected n) := by
      have g := h _ (List.mem_ofFn.mpr ⟨⟨j+1,delay n j a⟩,rfl⟩)
      dsimp only at g
      rw [rewire n i j a] at g
      exact beq_iff_eq.mp g
    have z := (low n).1
    by_cases p : i<n
    · have g := f i p
      simp at g
      exact g
    by_cases q : selected n<n
    · have g := f _ q
      simp at g
      omega
    omega
  rintro rfl
  exact selectedPass n

end Rule30.SparseTag.Square.Pivot
