import Rule30.WatchHeadBeaconTrial

/-!
A sequential version of the rule. Start with the binary half-width
in little-endian order, ending at its most significant one. Skip
one delimiter, then keep the second one and complement four bits.
Look ahead at most nine places in the remaining stream to decide
when to switch to the selected count. There is no counter for the
position of either one. Conversion of geometry to binary is outside
this stream operation.
-/
namespace Rule30.HeadBeacon.Stream
open Rotor.Front.Pair.Compass.Pulse (Word)

def zeros (n : Nat) := List.replicate n false

def trim (out : Word) : Word → Word
  | [] => out
  | _::w => if w[8]?.isSome then false::trim out w else out

def ending (p : Bool → Word) (w : Word) :=
  if w[4]?.isSome then trim (p false) w else p true

def pop (p : Bool → Word) : Word → Word
  | false::w => false::pop p w
  | true::a::b::c::d::w => true::(!a)::(!b)::(!c)::(!d)::ending p w
  | _ => []

def scan (p : Bool → Word) : Word → Word
  | [] => []
  | false::w => false::scan p w
  | true::w => false::pop p w

def slice (f : Nat → Bool) (s n : Nat) := (List.range' s n).map f
def binary (n : Nat) := slice n.testBit 0 (n.log2+1)
def columns (y : Row) (m : Nat) (b : Bool) :=
  slice (fun i => HeadRom.read y (1+(5*i+(if b then 1 else 2)))) 0 m

theorem size (f : Nat → Bool) (s n : Nat) : (slice f s n).length=n := by simp [slice]

theorem splitAt (f : Nat → Bool) (s n m : Nat) :
    slice f s (n+m)=slice f s n++slice f (s+n) m := by
  simp only [slice,←List.range'_append_1,List.map_append]

theorem one (f : Nat → Bool) (s n : Nat) :
    slice f s (n+1)=f s::slice f (s+1) n := by
  rw [slice,List.range'_succ,List.map_cons];rfl

theorem same {f g : Nat → Bool} {s n : Nat}
    (h : ∀ i,s≤i → i<s+n → f i=g i) : slice f s n=slice g s n := by
  apply List.map_congr_left
  intro i a
  have e := List.mem_range'.mp a
  obtain ⟨j,l,rfl⟩ := e
  simp;apply h <;> omega

theorem low {f : Nat → Bool} {s n : Nat}
    (h : ∀ i,s≤i → i<s+n → f i=false) : slice f s n=zeros n := by
  rw [same (g:=fun _ => false) h]
  simp [slice,List.map_const',zeros]

theorem zeroAdd (m n : Nat) : zeros (m+n)=zeros m++zeros n := by
  induction m with
  | zero => simp [zeros]
  | succ m ih =>
    rw [Nat.succ_add]
    unfold zeros at *
    rw [List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem lead (p : Bool → Word) (w : Word) (n : Nat) :
    scan p (zeros n++w)=zeros n++scan p w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zeros at *
    rw [List.replicate_succ,List.cons_append,scan,ih,List.cons_append]

theorem skip (p : Bool → Word) (w : Word) (n : Nat) :
    pop p (zeros n++w)=zeros n++pop p w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zeros at *
    rw [List.replicate_succ,List.cons_append,pop,ih,List.cons_append]

theorem cut (p w : Word) : trim p w=zeros (w.length-9)++p := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [trim,List.length_cons]
    split
    · rename_i h
      rw [isSome_getElem?] at h
      rw [show w.length+1-9=w.length-9+1 by omega,ih]
      unfold zeros
      rw [List.replicate_succ,List.cons_append]
    rename_i h
    rw [isSome_getElem?] at h
    rw [show w.length+1-9=0 by omega]
    rfl

theorem tail (p : Bool → Word) (w : Word) (k : Nat) (l : w.length=5*k+4) :
    ending p w=zeros (5*(k-1))++p (decide (k=0)) := by
  rw [ending]
  split
  · rename_i a
    rw [isSome_getElem?] at a
    rw [cut,show w.length-9=5*(k-1) by omega,decide_eq_false (by omega)]
  rename_i a
  rw [isSome_getElem?] at a
  rw [show k=0 by omega]
  rfl

theorem pad (p : Bool → Word) (w : Word) (o r : Nat) (a : o<r) :
    scan p (zeros o++true::(zeros (r-o-1)++w))=zeros r++pop p w := by
  rw [lead,scan,skip]
  have e : zeros r=zeros o++false::zeros (r-o-1) := by
    conv => lhs; rw [show r=o+(r-o-1+1) by omega,zeroAdd]
    unfold zeros;rw [List.replicate_succ]
  rw [e,List.append_assoc,List.cons_append]

end Rule30.HeadBeacon.Stream
