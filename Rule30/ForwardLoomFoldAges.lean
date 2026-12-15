import Rule30.ForwardLoomFoldPairs

/-! Two ordinary phase advances use the sorted and the actual
raw ranks. Their sum, up to a common period, always restores the
literal raw launch. The discrepancy has one of n dyadic orders. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch body limit added)
open Rotor.Front.Pair.Compass.Queue renaming append → cat
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state reaches)
open Spark.Source (group groupSize token program)
open Cadence (Flags)

def budget (n : Nat) := 2^(3*index n)
def cycle (n : Nat) := 2^(3*index n+4)
def delay (n : Nat) (w : Word) := launch 0 (sorted n w)
def initial (n : Nat) (w : Word) := cycle n-delay n w+launch 0 w
def age (n : Nat) (w : Word) := budget n-delay n w
def order (n d : Nat) := 3*interval n d+1
def diff (d : Nat) := body (chunk d false)-body (chunk d true)
def shift (n d : Nat) := 2^(3*interval n d)*diff d

theorem excess (m : Nat) :
    body (group false (m+1))=body (group true (m+1))+2*(7+64*((body (group false m)-
      body (group true m))/2)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have a (p : Bool) (k : Nat) : body (group p (k+1))=
        (if p then 38 else 52)+64*body (group p k) := by
      rw [group,cat,show (token p).length=2 from rfl]
      cases p <;> simp [token,body,Bool.toNat] <;> omega
    rw [a false (m+1),a true (m+1)]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    omega

theorem difference {d : Nat} (a : 0<d) :
    ∃u,body (chunk d false)=body (chunk d true)+2*u ∧ u%64=7 := by
  have e := excess (2*d-1)
  rw [Nat.sub_add_cancel (by omega : 1≤2*d)] at e
  exact ⟨_,e,by omega⟩

variable (n : Nat) {d b c : Nat} {w : Word} {s : Flags}

theorem dyadic {d : Nat} (a : 0<d) :
    ∃u,shift n d=2^(order n d)*u ∧ u%64=7 := by
  obtain ⟨v,e,f⟩ := difference a
  refine ⟨v,?_,f⟩
  rw [shift,diff,e,Nat.add_sub_cancel_left,order,Nat.pow_succ,Nat.mul_assoc]

theorem small (u : 0<n) (d : Nat) : order n d+6≤3*index n := by
  have := margin n u;unfold size at *;unfold order interval;omega

theorem enough (u : 0<n) (e : w.length=size n) : delay n w≤budget n := by
  apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
  apply Nat.pow_le_pow_right (by decide)
  rw [limit,sorted,sizePairs,e]
  have := margin n u;omega

theorem finish (u : 0<n) (e : w.length=size n) : delay n w+age n w=budget n :=
  Nat.add_sub_of_le (enough n u e)

theorem aligned (u : 0<n) (e : w.length=size n) :
    initial n w+delay n w=cycle n+launch 0 w := by
  have a := enough n u e
  have t : budget n≤cycle n := Nat.pow_le_pow_right (by decide) (by omega)
  unfold initial;omega

theorem legalDate (h : Valid n b s) (a : good n b c) :
    launch 0 (input n b c s)+age n (input n b c s)=launch (3*index n) [] := by
  have g := finish n (h.positive n) (lengthIn n h (Nat.le_of_dvd (h.positive n) a.2.2))
  rw [delay,preserved n h a.1] at g
  rw [Rotor.Front.Pair.Compass.Queue.vacant];exact g

theorem elapsedAt (h : Valid n b s) (a : good n b c) :
    elapsed program (input n b c s) (index n)=age n (input n b c s) := by
  have g := (reaches (p:=program) (w:=input n b c s) (k:=index n) (first n h a).2).2
  have d : (state program (input n b c s) (index n)).tape=[] := (first n h a).1
  rw [d,←legalDate n h a] at g
  exact Nat.add_left_cancel g

theorem rawDiff (h : Valid n b s) (a : c<b) :
    launch 0 (input n b c s)=delay n (input n b c s)+shift n (b-c) := by
  obtain ⟨v,e,f⟩ := difference (show 0<b-c by omega)
  obtain ⟨l,p,q⟩ := split n h a
  rw [delay,q,p,added,added,limit,l,Nat.zero_add,cat,cat,chunk,chunk,groupSize,groupSize]
  rw [shift,diff,e,Nat.add_sub_cancel_left]
  unfold chunk at e
  rw [e,Nat.mul_add,Nat.mul_add,Nat.mul_add (2^(3*interval n (b-c)))]
  omega

theorem phase (h : Valid n b s) (l : c≤n) :
    initial n (input n b c s)=cycle n+shift n (b-c) := by
  have g := aligned n (h.positive n) (lengthIn n h l)
  obtain a|a : b≤c ∨ c<b := by omega
  · have z : shift n (b-c)=0 := by
      rw [show b-c=0 by omega,shift,show diff 0=0 from rfl,Nat.mul_zero]
    rw [delay,preserved n h a] at g
    omega
  rw [rawDiff n h a] at g;omega

end Rule30.ForwardLoom.Fold
