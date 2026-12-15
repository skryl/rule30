import Rule30.SparseTag

/-!
Reading a finite prefix from a moving right edge. In these
coordinates the inverse is triangular. Both directions use two
bits of state per sweep. No search through possible inputs is used.
-/
namespace Rule30.SparseTag.Archive

def advance (a b : Bool) : Bits → Bits
  | [] => []
  | c::u => localRule c a b :: advance c a u

def undo (a b : Bool) : Bits → Bits
  | [] => []
  | c::u =>
    let v := localRule c a b
    v :: undo v a u

theorem nextSize (a b : Bool) (xs : Bits) :
    (advance a b xs).length=xs.length := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => simp only [advance,List.length_cons,ih]

theorem previous (a b : Bool) (xs ys : Bits) :
    ∃ zs, undo a b (advance a b xs++ys)=xs++zs := by
  induction xs generalizing a b with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨zs,e⟩ := ih x a
    have s : localRule (localRule x a b) a b=x := by cases x <;> cases a <;> cases b <;> rfl
    exact ⟨zs,by simp only [advance,List.cons_append,undo,s,e]⟩

def ahead (u : Bits) : Nat → Bits
  | 0 => u
  | t+1 => advance false false (ahead u t)

def recover (u : Bits) : Nat → Bits
  | 0 => u
  | t+1 => recover (undo false false u) t

theorem rollback (u v : Bits) (t : Nat) :
    ∃ z, recover (ahead u t++v) t=u++z := by
  induction t generalizing v with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨_,e⟩ := previous false false (ahead u t) v
    rw [ahead,recover,e]
    exact ih _

def rays (x : Row) (i : Int) : Nat → Bits
  | 0 => []
  | n+1 => x i::rays x (i-1) n

theorem shift (x : Row) (i : Int) (n : Nat) :
    rays (step x) (i+1) n=advance (x (i+1)) (x (i+2)) (rays x i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [rays,rays,advance,step,Int.add_sub_cancel,show i+1+1=i+2 by omega]
    have e := ih (i-1)
    rw [Int.sub_add_cancel,show i-1+2=i+1 by omega] at e
    rw [e]

def End (x : Row) (r : Nat) := x r=true ∧ ∀ i : Int, i>r → x i=false

theorem End.next {x : Row} {r : Nat} (h : End x r) : End (step x) (r+1) := by
  constructor
  · rw [step,show (↑(r+1:Nat):Int)-1=r by omega,h.1,h.2 _ (by omega),h.2 _ (by omega)]
    rfl
  intro i a
  rw [step,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem End.after {x : Row} {r : Nat} (h : End x r) (t : Nat) : End (run x t) (r+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

theorem travel {x : Row} {r : Nat} (h : End x r) (n t : Nat) :
    rays (run x t) (r+t : Nat) n=ahead (rays x r n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,show (↑(r+(t+1):Nat):Int)=↑(r+t:Nat)+1 by omega,shift,ih,
      (h.after t).2 _ (by omega),(h.after t).2 _ (by omega)]
    rfl

theorem raysAppend (x : Row) (i : Int) (m n : Nat) :
    rays x i (m+n)=rays x i m++rays x (i-m) n := by
  induction m generalizing i with
  | zero => simp [rays]
  | succ m ih =>
    rw [Nat.succ_add,rays,rays,ih,List.cons_append,
      show i-1-↑m=i-↑(m+1:Nat) by omega]

def block : Bits → Bits
  | [] => [false]
  | x::xs => true::x::block xs

def strip : Bits → Bits
  | true::b::bs => b::strip bs
  | _ => []

def message (w : Bits) := true::block w
def parse (u : Bits) := strip u.tail

theorem parsed (w v : Bits) : parse (message w++v)=w := by
  change strip (block w++v)=w
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [block,List.cons_append,strip,ih]

theorem outset (w : Bits) (r : Nat) :
    (ahead (message w) r).length=2*w.length+2 ∧
    (ahead (message w) r).head?=some true := by
  induction r with
  | zero =>
    have e : (block w).length=2*w.length+1 := by
      induction w with
      | nil => rfl
      | cons b bs ih =>
        rw [block,List.length_cons,List.length_cons,List.length_cons,ih];omega
    rw [ahead,message,List.length_cons,e];exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [ahead,nextSize]
    refine ⟨ih.1,?_⟩
    cases e : ahead (message w) r with
    | nil => rw [e] at ih;cases ih.2
    | cons b bs =>
      have t : b=true := by simpa [e] using ih.2
      rw [t];rfl

theorem advanceClock (u : Bits) (r t : Nat) :
    ahead (ahead u r) t=ahead u (r+t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ahead,ih,←Nat.add_assoc,ahead]

def get (x : Row) (r : Nat) := parse (recover (rays x r (r+1)) r)

structure Stored (x : Row) (r : Nat) (w : Bits) : Prop where
  tip : End x r
  fits : 2*w.length+2≤r+1
  body : rays x r (2*w.length+2)=ahead (message w) r

theorem Stored.restored {x : Row} {r : Nat} {w : Bits} (h : Stored x r w) (t : Nat) :
    get (run x t) (r+t)=w := by
  have u := travel h.tip (2*w.length+2) t
  rw [h.body,advanceClock] at u
  let m := r+t+1-(2*w.length+2)
  have le := h.fits
  have e : r+t+1=2*w.length+2+m := by unfold m;omega
  rw [get,e,raysAppend,u]
  obtain ⟨z,f⟩ := rollback (message w) (rays (run x t) (↑(r+t:Nat)-↑(2*w.length+2:Nat)) m) (r+t)
  rw [f,parsed]

def last (x : Row) : Nat → Nat
  | 0 => 0
  | r+1 => if x (↑(r+1:Nat)) then r+1 else last x r

theorem End.locate {x : Row} {p : Nat} (h : End x p) {r : Nat} (a : p≤r) :
    last x r=p := by
  induction r with
  | zero => rw [show p=0 by omega];rfl
  | succ r ih =>
    rw [last]
    by_cases g : p=r+1
    · subst p
      rw [h.1,if_pos rfl]
    rw [h.2 _ (by omega),if_neg (by decide),ih (by omega)]

end Rule30.SparseTag.Archive
