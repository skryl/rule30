import Rule30.DoubleRelayBobbinTrackShape

/-! Two families of test messages for the eight-appendant table.
The smaller family consists exclusively of ordinary eight-bit
Weave input letters. The larger uses slots 2 and 3 as well. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def radix (both : Bool) : Nat := if both then 4 else 2
def request (both a b : Bool) : Word :=
  [!a,a,both && !b,both && b,false,false,false,false]
def first (a : Bool) : Word :=
  [false,false,!a,a,false,false,false,false,false,false,false,false]
def second (b : Bool) : Word :=
  [!b,b,false,false,false,false,false,false]
def answer (both a b : Bool) : Word :=
  first a ++ if both then second b else []

/-- One of slots 0 and 1 fires. In the larger family, so does one
of slots 2 and 3. The phase returns to zero on the untouched tail. -/
theorem round (P tail : Word) (both a b : Bool) :
    iterateSource CTS.next (CTS.initial (Shape.table P) (request both a b++tail)) 8 =
      CTS.initial (Shape.table P) (tail++answer both a b) := by
  cases both
  · cases a <;> cases b <;> simp [iterateSource,CTS.initial,CTS.next,request,answer] <;>
      exact ⟨by change 8%8=0;decide,rfl⟩
  · have e : iterateSource CTS.next
        (CTS.initial (Shape.table P) (request true a b++tail)) 8 =
        CTS.initial (Shape.table P) ((tail++first a)++second b) := by
      cases a <;> cases b <;> simp [iterateSource,CTS.initial,CTS.next,request] <;>
        exact ⟨by change 8%8=0;decide,rfl⟩
    rw [e,List.append_assoc]
    rfl

/-- The low base-2 or base-4 digits, in transmission order. -/
def message (f : Bool → Bool → Bool → Word) (both : Bool) : Nat → Nat → Word
  | 0,_ => []
  | n+1,i => f both (decide (i%2=1)) (decide (i%4≥2))++
      message f both n (i/radix both)

def ask := message request
def reply := message answer

theorem legal (n i : Nat) : ∃v,ask false n i=Weave.input v := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih (i/radix false)
    refine ⟨decide (i%2=1)::v,?_⟩
    rw [ask,message,←ask,h,Weave.input,Weave.input,List.flatMap_cons]
    cases decide (i%2=1) <;> rfl

theorem size (both : Bool) (n i : Nat) : (ask both n i).length=8*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [ask,message,List.length_append,←ask,ih,Nat.mul_succ,Nat.add_comm]
    rfl

theorem steps (P tail : Word) (both : Bool) (n i : Nat) :
    iterateSource CTS.next (CTS.initial (Shape.table P) (ask both n i++tail)) (8*n) =
      CTS.initial (Shape.table P) (tail++reply both n i) := by
  induction n generalizing tail i with
  | zero => exact congrArg (CTS.initial _) (List.append_nil tail).symm
  | succ n ih =>
    rw [ask,message,←ask,List.append_assoc,Nat.mul_succ,Nat.add_comm (8*n) 8]
    have s (x : CTS.Config (Shape.table P)) (k : Nat) :
        iterateSource CTS.next x (8+k)=iterateSource CTS.next (iterateSource CTS.next x 8) k :=
      by rw [Nat.add_comm];rfl
    rw [s,round,List.append_assoc,ih,List.append_assoc,reply,message]

theorem recover (both : Bool) (n i j : Nat) (l : i<radix both^n) (r : j<radix both^n)
    (e : ask both n i=ask both n j ∨ reply both n i=reply both n j) : i=j := by
  induction n generalizing i j with
  | zero => rw [Nat.pow_zero] at l r;omega
  | succ n ih =>
    rw [Nat.pow_succ] at l r
    have smaller : i/radix both=j/radix both := by
      apply ih
      · cases both <;> simp only [radix,Bool.false_eq_true,if_false,if_true] at * <;> omega
      · cases both <;> simp only [radix,Bool.false_eq_true,if_false,if_true] at * <;> omega
      rcases e with e|e
      · rw [ask,message,message] at e
        exact .inl (List.append_inj e rfl).2
      rw [reply,message,message] at e
      exact .inr (List.append_inj e (by cases both <;> rfl)).2
    cases both <;> rcases e with e|e <;>
      simp [radix,ask,reply,message,request,answer,first,second] at smaller e <;> omega

end Rule30.ForwardLoom.Bobbin.Fifo.Block
