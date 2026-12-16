import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetter

/-! Independent input triples write a whole arbitrary binary message in the first pass. The first generated middle high has the true FIFO address, regardless of later triples. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open HiddenTile.Ivy.Fifo (Word)
abbrev Bits := Nat → Bool

def group (f : Nat → Word) (j : Nat) : Nat → Word
  | 0 => []
  | m+1 => f j ++ group f (j+1) m

theorem snoc (f : Nat → Word) (j m : Nat) :
    group f j (m+1)=group f j m++f (j+m) := by
  induction m generalizing j with
  | zero => simp [group]
  | succ m ih =>
    rw [group,ih,group.eq_2 f j m,show j+1+m=j+(m+1) by omega,List.append_assoc]

def source (n : Nat) (p : Bits) := group (send ∘ p) 0 n
def output (n : Nat) (p : Bits) := group (reply ∘ p) 0 n
def head (i n : Nat) (p : Bits) := group (send ∘ p) i (n-i)
def rest (i n : Nat) (p : Bits) := group (reply ∘ p) i (n-i)
def Leading (p : Bits) (i : Nat) := ∀j<i,p j=false

variable {n i : Nat} {p : Bits}

theorem padding (h : Leading p i) : output i p=pad i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have u : output i p=pad i := ih fun j e => h j (by omega)
    unfold output at *
    rw [snoc,u,Nat.zero_add,Function.comp_apply,h _ (by omega)]
    exact Penta.Heddle.move neutral i

theorem count (f : Nat → Word) (h : ∀j,(f j).length=3) (i m : Nat) :
    (group f i m).length=3*m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [group,List.length_append,h,ih];omega

/-- The independent bits are allowed to take arbitrary values,
including any further marks after the first one. -/
theorem stage (p : Bits) (e : i≤n) :
    tape (source n p) (3*i)=head i n p++output i p := by
  induction i with
  | zero => rw [show output 0 p=[] by rfl,List.append_nil];rfl
  | succ i ih =>
    have u := ih (by omega)
    rw [head,show n-i=n-(i+1)+1 by omega,group,List.append_assoc] at u
    have q := write (p i) u
    rw [q,List.append_assoc,head,output,output,snoc,Nat.zero_add]
    rfl

theorem raw (p : Bits) (l : i<n) :
    tape (source n p) (3*i)=send (p i)++(head (i+1) n p++output i p) := by
  rw [stage p (by omega),head,show n-i=n-(i+1)+1 by omega,group,List.append_assoc]
  rfl

theorem sweep (p : Bits) (n : Nat) : tape (source n p) (3*n)=output n p := by
  rw [stage p (by omega),head,Nat.sub_self];rfl

theorem read (p : Bits) (l : i<n) : partAt (source n p) i=send (p i) :=
  partRead (a:=!(p i)) (b:=false) (c:=p i) (raw p l)

theorem split (h : Leading p i) (e : i≤n) :
    output n p=pad i++rest i n p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (fun j l => h j (by omega)) (by omega),
        rest,show n-i=n-(i+1)+1 by omega,group,Function.comp_apply,h _ (by omega),
        ←List.append_assoc]
    have m : pad i++reply false=pad (i+1) := Penta.Heddle.move neutral i
    rw [m];rfl

theorem pending (l : i<n) (h : Leading p i) :
    tape (source n p) (3*(n+i))=reply (p i)++(rest (i+1) n p++pad i) := by
  have a := (sweep p n).trans (split h (Nat.le_of_lt l))
  rw [rotate i n a,rest,show n-i=n-(i+1)+1 by omega,group,List.append_assoc]
  rfl

theorem generated (l : i<n) (h : Leading p i) :
    partAt (source n p) (n+i)=reply (p i) :=
  partRead (a:=true) (b:=p i) (c:=false) (pending l h)

theorem address (l : i<n) (h : Leading p i) (v : p i=true) :
    let w := source n p
    (tape w (3*i+2)).head?=some true ∧ post (3*i+2) true=reply true ∧
    3*i+2+(tape w (3*i+2)).length+1=3*(n+i)+1 ∧
    (tape w (3*(n+i)+1)).head?=some true := by
  have g := raw p l
  have k := pending l h
  rw [v] at g k
  have a := two (a:=false) (b:=false) (v:=true::(head (i+1) n p++output i p)) g
  have r := heads (a:=true) (b:=true) (c:=false) k
  refine ⟨by rw [a];rfl,?_,?_,r.2.1⟩
  · rw [post,Penta.Veil.issue,last];rfl
  change 3*i+2+(tape (source n p) (3*i+2)).length+1=_
  rw [a,List.length_append,List.length_cons,List.length_append,head,padding h,
      count _ (by intro j;rfl),countPad]
  change 3*i+2+(3*(n-(i+1))+3*i+1+0)+1=_
  omega

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
