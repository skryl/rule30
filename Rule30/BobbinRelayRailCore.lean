import Rule30.BobbinRelayRecPhysical

/-!
Three successive scan carries at a moving cut. Any prescribed terminal
triple allows a fresh suffix to be supplied after three scans, with at
most six extra sites of spatial dependence for fixed periodic stock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail
open RingScan Carry Shadow.Control
set_option Elab.async false

abbrev Signal := Carry × Carry × Carry

def inlet (x : Tape) (n : Nat) : Signal :=
  (state x n,state (scan x) n,state (scan (scan x)) n)

def move (q : Signal) (b : Bool) : Signal :=
  let r := q.1.next b
  let s := q.2.1.next r.bit
  (r,s,q.2.2.next s.bit)

def sweep (q : Signal) (x : Tape) : Nat → Signal
  | 0 => q
  | i+1 => move (sweep q x i) (x i)

def emit (q : Signal) (x : Tape) : Tape := fun i => (sweep q x (i+1)).2.2.bit

theorem stream (x : Tape) (n i : Nat) :
    inlet x (n+i)=sweep (inlet x n) (drop x n) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,sweep,←ih]
    rfl

theorem read (x : Tape) (n : Nat) :
    drop (passes x 3) n=emit (inlet x n) (drop x n) := by
  funext i
  rw [drop,emit,←stream,←Nat.add_assoc]
  rfl

theorem agree {x y : Tape} {i : Nat} (h : ∀ j<i,x j=y j) (q : Signal) :
    sweep q x i=sweep q y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sweep,sweep,ih (fun j l => h j (by omega)),h i (by omega)]

theorem compare {x y : Tape} {n i : Nat} (h : ∀ j<n,x j=y j)
    (q : Signal) (lt : i<n) : emit q x i=emit q y i :=
  congrArg (fun t : Signal => t.2.2.bit)
    (agree (i:=i+1) (fun j l => h j (by omega)) q)

def fill (q : Carry) (x : Tape) : Tape
  | 0 => x 0 ^^ q.opened
  | 1 => x 1 ^^ (x 0 || q.bit)
  | i+2 => push x (i+2)

theorem unpack (q : Carry) (x : Tape) : send q (fill q x)=x := by
  let y := fill q x
  have h (i : Nat) : (carry q y (i+1)).bit=x i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [carry,(RingScan.signal _ _).1]
      match i with
      | 0 => simp [y,carry,fill,Bool.xor_assoc]
      | i+1 =>
        have e : (carry q y (i+1)).opened=(x i || (carry q y i).bit) := by
          rw [←ih i (by omega),carry]
          exact (RingScan.signal _ _).2
        rw [e]
        match i with
        | 0 => simp [y,carry,fill,Bool.xor_assoc]
        | i+1 =>
          rw [ih i (by omega)]
          simp [y,fill,push,Bool.xor_assoc]
  exact funext h

def load (q : Signal) (s : Tape) := fill q.1 (fill q.2.1 (fill q.2.2 s))

theorem unload {x s : Tape} {q : Signal} {n : Nat}
    (h : inlet x n=q) (k : drop x n=load q s) :
    drop (passes x 3) n=s := by
  subst q
  rw [passes,passes,passes,passes,handover,handover,handover,k]
  simp only [load,inlet,unpack]

theorem fillLocal {x y : Tape} {n : Nat} (h : ∀ i<n,x i=y i)
    (q : Carry) (i : Nat) (l : i<n) : fill q x i=fill q y i := by
  match i with
  | 0 => rw [fill,fill,h _ l]
  | 1 => rw [fill,fill,h _ l,h _ (by omega)]
  | i+2 => exact Rec.pushSame h i.succ.succ l

theorem loadLocal {x y : Tape} {n : Nat} (h : ∀ i<n,x i=y i)
    (q : Signal) (i : Nat) (l : i<n) : load q x i=load q y i :=
  fillLocal (fillLocal (fillLocal h q.2.2) q.2.1) q.1 i l

theorem fillWindow {x y : Tape} {n i : Nat} (r : n+2≤i)
    (e : ∀ j,n≤j → x j=y j) (q : Carry) : fill q x i=push y i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
  rw [Nat.add_comm,fill,push,push,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem loadWindow (x : Tape) (q : Signal) (i : Nat) (r : 6≤i) :
    load q x i=steps x 3 i :=
  fillWindow (n:=4) r (fun _ l =>
    fillWindow (n:=2) l (fun _ m =>
      fillWindow (n:=0) m (fun _ _ => rfl) q.2.2) q.2.1) q.1

end Rule30.ForwardLoom.Bobbin.Relay.Rail
