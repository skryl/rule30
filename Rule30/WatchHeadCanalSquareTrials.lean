import Rule30.WatchHeadCanalSquareBits

/-! Exact control pairs at all trials. At stage i+1 compare the
same two positions of the two input arms whether either is
missing or not. -/
namespace Rule30.SparseTag.Square
open Octet (slot)
open Cable.Duplex (Pair Program valid)
set_option maxRecDepth 4500

def count (n : Nat) := Duel.budget (size n)+n+2
def pair (n : Nat) (w : Bits) (i : Nat) : Pair :=
  if 0<i ∧ i≤n then (probeBit n w (i-1),slot w (right n+(i-1))) else (true,true)
def trials (n : Nat) (w : Bits) : Program :=
  List.ofFn fun i : Fin (count n) => pair n w i.val
def repeatHigh (n : Nat) : Program := List.replicate n (true,true)
def afterBits (n i : Nat) := repeatHigh (count n-(i+1))

variable (n i : Nat) (z : Bool)

theorem fits (w : Bits) : (trials n w).length=count n := List.length_ofFn
theorem delay (l : i<n) : i+1<count n := by unfold count;omega

theorem ok : valid (repeatHigh n)=true := by
  rw [valid,List.all_eq_true]
  intro p h
  have := (List.mem_replicate.mp h).2
  rw [this];rfl

theorem long : (repeatHigh n).length=n := List.length_replicate

theorem atTrial (w : Bits) (l : i<count n) :
    (trials n w)[i]'(by rw [fits];exact l)=pair n w i :=
  List.getElem_ofFn _

theorem diagonal (k : Nat) : pair n (intact n) k=(true,true) := by
  unfold pair;split
  · rename_i l
    rw [leftIntact n _ (by omega),rightAt n (.inl rfl) _ (by omega)]
  rfl

theorem pointwise (h : i<n) (k : Nat) :
    pair n (defect n i z) k=(decide (k≠i+1),true) := by
  unfold pair;split
  · rename_i l
    rw [leftDefect n i z h _ (by omega),rightAt n (.inr ⟨i,h,z,rfl⟩) _ (by omega)]
    by_cases e : k=i+1
    · rw [decide_eq_false (by omega),decide_eq_false (by omega)]
    rw [decide_eq_true (by omega),decide_eq_true (by omega)]
  rw [decide_eq_true (by omega)]

theorem cutting {w : Bits} {p : Pair} (l : i<count n)
    (h : ∀k,pair n w k=if k=i then p else (true,true)) :
    trials n w=repeatHigh i++p::afterBits n i := by
  apply List.ext_getElem
  · rw [fits,List.length_append,long,List.length_cons,afterBits,long];omega
  intro j a b
  rw [fits] at a
  simp only [atTrial n j w a,h]
  by_cases e : j<i
  · rw [List.getElem_append_left (by rw [long];exact e),if_neg (by omega)]
    simp only [repeatHigh,List.getElem_replicate]
  rw [List.getElem_append_right (by rw [long];omega)]
  by_cases q : j=i
  · subst j;simp only [long,Nat.sub_self,List.getElem_cons_zero,if_true]
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i≠0 by omega)
  simp only [long,r,List.getElem_cons_succ,afterBits,repeatHigh,List.length_replicate,List.getElem_replicate,if_neg q]

theorem positivePairs (l : i<count n) :
    trials n (intact n)=repeatHigh i++(true,true)::afterBits n i :=
  cutting n i l (fun k => by rw [diagonal,ite_self])

theorem negativePairs (h : i<n) :
    trials n (defect n i z)=repeatHigh (i+1)++(false,true)::afterBits n (i+1) := by
  apply cutting n _ (delay n i h)
  intro k
  rw [pointwise n i z h]
  by_cases e : k=i+1 <;> simp [e]

theorem answer (p : Pair) :
    valid (repeatHigh i++p::afterBits n i)=(p.1 == p.2) := by
  have v : valid (afterBits n i)=true := ok _
  have u := ok i
  unfold valid at *
  rw [List.all_append,List.all_cons,u,v,Bool.true_and,Bool.and_true]

theorem accept : valid (trials n (intact n))=true := by
  rw [positivePairs n 0 (by unfold count;omega),answer];rfl

theorem reject (h : i<n) : valid (trials n (defect n i z))=false := by
  rw [negativePairs n i z h,answer];rfl

end Rule30.SparseTag.Square
