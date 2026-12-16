import Rule30.PentaHeddleSweep

/-! The first pass has exactly one write per pair. The second
pass consumes its output, including the recurring branch. -/
namespace Rule30.Penta.Heddle
open HiddenTile.Ivy.Fifo (Word line table)
set_option Elab.async false

variable (b : Bool) (n i : Nat)

theorem pairRead (w v : Word) (i : Nat) (a d : Bool)
    (e : line loom w (2*i)=a::d::v) :
    (line loom w (2*i)).head?=some a ∧ (line loom w (2*i+1)).head?=some d := by
  rw [e,Veil.update _ _ _ _ _ e];exact ⟨rfl,rfl⟩

theorem old (l : i<n) :
    (tape b n (2*i)).head?=some b ∧ (tape b n (2*i+1)).head?=some (!b) := by
  have h := first b n i (Nat.le_of_lt l)
  rw [show n-i=n-i-1+1 by omega,input,block] at h
  exact pairRead _ (input b (n-i-1)++output b i) i b (!b) h

theorem generated (l : i<n) :
    (tape b n (2*(n+i))).head?=some (!b) ∧
      (tape b n (2*(n+i)+1)).head?=some (!b) := by
  have h := second b n i (Nat.le_of_lt l)
  rw [show n-i=n-i-1+1 by omega,output,block] at h
  exact pairRead _ (output b (n-i-1)++block (reply b) i) _ _ _ h

def head (b : Bool) (n k : Nat) := if k<2*n ∧ k%2=0 then b else !b

theorem reads (k : Nat) (l : k<4*n) : (tape b n k).head?=some (head b n k) := by
  by_cases e : k<2*n
  · have h := old b n (k/2) (by omega)
    by_cases y : k%2=0
    · rw [head,if_pos ⟨e,y⟩]
      have a := h.1
      rwa [show 2*(k/2)=k by omega] at a
    rw [head,if_neg (by omega)]
    have a := h.2
    rwa [show 2*(k/2)+1=k by omega] at a
  have h := generated b n (k/2-n) (by omega)
  rw [head,if_neg (by omega)]
  by_cases y : k%2=0
  · have a := h.1
    rwa [show 2*(n+(k/2-n))=k by omega] at a
  have a := h.2
  rwa [show 2*(n+(k/2-n))+1=k by omega] at a

def sender (b : Bool) (i : Nat) := 2*i+(!b).toNat

theorem tail (l : i<n) :
    (tape b n (sender b i)).head?=some true ∧
    sender b i+(tape b n (sender b i)).length=2*n+2*i ∧
    table loom (sender b i)=[!b,!b] := by
  have u : (tape b n (2*i)).length=2*n := by
    rw [first b n i (Nat.le_of_lt l),input,output,List.length_append,count,count]
    simp;omega
  cases b with
  | true =>
    change (tape true n (2*i)).head?=some true ∧
      2*i+(tape true n (2*i)).length=2*n+2*i ∧ table loom (2*i)=[false,false]
    exact ⟨(old true n i l).1,by omega,even i⟩
  | false =>
    have h := first false n i (Nat.le_of_lt l)
    rw [show n-i=n-i-1+1 by omega,input,block] at h
    have a : line loom (input false n) (2*i)=false::true::(input false (n-i-1)++output false i) := h
    have g := Veil.update _ _ _ _ _ a
    change (tape false n (2*i+1)).head?=some true ∧
      2*i+1+(tape false n (2*i+1)).length=2*n+2*i ∧ table loom (2*i+1)=[true,true]
    refine ⟨(old false n i l).2,?_,odd i⟩
    rw [tape,a,List.length_cons] at u
    rw [tape,g,Veil.issue]
    simp at u ⊢;omega

end Rule30.Penta.Heddle
