import Rule30.BobbinLogicLayout
import Rule30.BobbinLogicCapacity

/-! Choose equal-length inputs with independently repeated messages.
After the eight-rule queue removes the first copy of the first
message, its reply belongs behind every copy of the second. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Action (rep)
set_option Elab.async false

def copies (u : Word) : Nat → Word
  | 0 => []
  | n+1 => u++copies u n

theorem copies.size (u : Word) (n : Nat) : (copies u n).length=u.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem copies.code (c : Layout) (u : Word) (n : Nat) :
    c.code (copies u n)=rep (c.code u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,Layout.join,ih,rep]

theorem copies.legal (u : Word) (n : Nat) :
    copies (Weave.input u) n=Weave.input (copies u n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,copies,ih,Weave.input,Weave.input,Weave.input,List.flatMap_append]

def rest (both : Bool) (h n i : Nat) := copies (ask both n i) (5^h-1)
def filler (both : Bool) (h n j : Nat) := copies (ask both (n+n) j) (5^h)
def trial (both : Bool) (h n i j : Nat) :=
  copies (ask both n i) (5^h) ++ filler both h n j
def result (both : Bool) (h n i j : Nat) :=
  rest both h n i ++ filler both h n j ++ reply both n i

theorem width (both : Bool) (h n i j : Nat) :
    (trial both h n i j).length=24*n*5^h := by
  rw [trial,filler,List.length_append,copies.size,copies.size,size,size,←Nat.add_mul,
    show 8*n+8*(n+n)=24*n by omega]

theorem restricted (h n i j : Nat) : ∃v,trial false h n i j=Weave.input v := by
  obtain ⟨a,x⟩ := legal n i
  obtain ⟨b,y⟩ := legal (n+n) j
  refine ⟨copies a (5^h)++copies b (5^h),?_⟩
  rw [trial,filler,x,y,copies.legal,copies.legal,Weave.input,Weave.input,Weave.input,
    List.flatMap_append]

theorem peel (u : Word) (h : Nat) : copies u (5^h)=u++copies u (5^h-1) := by
  have a : 5^h-1+1=5^h := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  exact (congrArg (copies u) a).symm

theorem outcome (P : Word) (both : Bool) (h n i j : Nat) :
    iterateSource CTS.next (CTS.initial (Shape.table P) (trial both h n i j)) (8*n)=
      CTS.initial (Shape.table P) (result both h n i j) := by
  rw [trial,peel,List.append_assoc,steps]
  rfl

private theorem same (u v : Tape) (a : u.length=v.length) (n : Nat) :
    (rep u n).length=(rep v n).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,rep,List.length_append,List.length_append,ih,a]

private theorem back {u v : Tape} (a : u.length=v.length) (h : Nat)
    (e : rep u (5^h)=rep v (5^h)) : u=v := by
  obtain ⟨k,b⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
    (show 0<5^h from Nat.pow_pos (by decide)))
  rw [b,rep,rep] at e
  exact List.append_inj_left e a

/-- The initial representation is arbitrary. The destination only
needs to distinguish 10 and 01. The final write phase is ignored. -/
structure Change where
  before : Layout
  after : Layout
  apart : after.distinct

def Change.realizes (c : Change) (k : Nat) (w v : Word) :=
  (turns (c.before.load w) k).ones=(c.after.load v).ones

theorem grid (c : Change) (both : Bool) (h n k : Nat) (l : k≤h) :
    Grid (radix both^n) (radix both^(n+n))
      (fun i j => c.realizes k (trial both h n i j) (result both h n i j)) := by
  obtain ⟨_,f,g,z⟩ := separate c.before.write c.before.left c.before.right l
  refine ⟨fun i => f (c.before.code (ask both n i)),
    fun j => g (c.before.code (ask both (n+n) j)),
    fun i => c.after.left++c.after.code (rest both h n i),
    fun j => c.after.code (filler both h n j),
    fun i => c.after.code (reply both n i)++c.after.right,?_,?_,?_,?_,?_⟩
  · intro i j e
    simp only [Change.realizes,Layout.load,trial,filler,Layout.join,copies.code,
      result,←List.append_assoc] at e
    rw [z] at e
    simpa only [filler,copies.code,List.append_assoc] using e
  · intro i j
    simp only [filler,copies.code]
    exact same _ _ (Layout.questions c.apart both (n+n) i j).1 _
  · intro i j
    simp only [List.length_append,(Layout.answers c.apart both n i j).1]
  · intro i j a b e
    obtain ⟨r,s⟩ := Layout.questions c.apart both (n+n) i j
    simp only [filler,copies.code] at e
    exact recover both _ _ _ a b (.inl (s (back r h e)))
  · intro i j a b e
    exact recover both _ _ _ a b (.inr ((Layout.answers c.apart both n i j).2
      (List.append_cancel_right e)))

end Rule30.ForwardLoom.Bobbin.Fifo.Block
