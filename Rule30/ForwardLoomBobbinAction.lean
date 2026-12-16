import Rule30.ForwardLoomBobbinDrive

/-! Each FIFO word acts on a sequence of entering write positions,
one per generation. Each coordinate is translated modulo five by
a function only of the earlier entering positions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

def act (w : Tape) : Tape → Tape
  | [] => []
  | p::xs => (send p w).write :: act (send p w).ones xs

def below (w : Tape) : Tape → Tape
  | [] => w
  | p::xs => below (send p w).ones xs

def shift (w : Tape) (xs : Tape) := (send 0 (below w xs)).write

theorem length (w xs : Tape) : (act w xs).length=xs.length := by
  induction xs generalizing w with
  | nil => rfl
  | cons p xs ih => rw [act,List.length_cons,ih,List.length_cons]

theorem none (xs : Tape) : act [] xs=xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => change p::act [] xs=_;rw [ih]

theorem append (a b xs : Tape) : act (a++b) xs=act b (act a xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons p xs ih =>
    rw [act,send.append,act,act]
    exact congrArg (List.cons _) (ih _ _)

theorem extend (w xs ys : Tape) :
    act w (xs++ys)=act w xs++act (below w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons p xs ih => rw [List.cons_append,act,act,below,ih,List.cons_append]

theorem below.append (w xs ys : Tape) :
    below w (xs++ys)=below (below w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons p xs ih => rw [List.cons_append,below,ih,below]

theorem below.product (a b xs : Tape) :
    below (a++b) xs=below a xs++below b (act a xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons p xs ih =>
    rw [below,send.append,below,act,below]
    exact ih _ _

theorem translate (w : Tape) (p : Digit) :
    (send p w).write=p+(send 0 w).write := by
  induction w generalizing p with
  | nil => rw [send.nil,send.nil];exact (show ∀d : Digit,d=d+0 by decide) p
  | cons a w ih =>
    have f (d p a : Digit) : next p a+d=p+(next 0 a+d) := by decide +revert
    rw [send.cons,send.cons]
    change (send (next p a) w).write=p+(send (next 0 a) w).write
    rw [ih (next p a),ih (next 0 a),f]

theorem last (w xs : Tape) (p : Digit) :
    act w (xs++[p])=act w xs++[p+shift w xs] := by
  rw [extend,act,act,translate]
  rfl

theorem shift.product (a b xs : Tape) :
    shift (a++b) xs=shift a xs+shift b (act a xs) := by
  rw [shift,below.product,send.append]
  exact translate _ _

theorem split {xs : Tape} {k : Nat} (l : xs.length=k+1) :
    ∃ys p,xs=ys++[p] ∧ ys.length=k := by
  cases a : xs.reverse with
  | nil => have h := congrArg List.length a;simp [l] at h
  | cons p ys =>
    have h := congrArg List.reverse a
    simp at h
    exact ⟨_,_,h,by rw [h,List.length_append,List.length_reverse] at l;simpa using l⟩

def rep (w : Tape) : Nat → Tape
  | 0 => []
  | n+1 => w++rep w n

theorem rep.add (w : Tape) (n m : Nat) : rep w (n+m)=rep w n++rep w m := by
  induction n with
  | zero => rw [Nat.zero_add,rep,List.nil_append]
  | succ n ih => rw [Nat.succ_add,rep,ih,rep,List.append_assoc]

theorem rep.back (w : Tape) (n : Nat) : rep w (n+1)=rep w n++w := by
  rw [rep.add,show rep w 1=w by simp [rep]]

theorem rep.mul (w : Tape) (m n : Nat) : rep w (m*n)=rep (rep w m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,rep.add,ih,rep.back _ n]

theorem rep.first (w : Tape) (p : Digit) (xs : Tape) :
    act (rep w 5) (p::xs)=p::act (below (rep w 5) [p]) xs := by
  change act (rep w 5) ([p]++xs)=_
  rw [extend,show act (rep w 5) [p]=[p] by
    have e (p d : Digit) : p+d+d+d+d+d=p := by decide +revert
    have r (p : Digit) : act w [p]=[p+(send 0 w).write] := by rw [act,act,translate]
    simp only [rep,append,none,r]
    exact congrArg (fun i=>[i]) (e _ _)]
  rfl

theorem order (w xs : Tape) (k : Nat) (l : xs.length=k) :
    act (rep w (5^k)) xs=xs := by
  induction k generalizing w xs with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero l
    rw [h,act]
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      have h (n : Nat) :
          act (rep (rep w 5) n) (p::xs)=p::act (rep (below (rep w 5) [p]) n) xs := by
        induction n with
        | zero => rw [rep,rep,none,none]
        | succ n hi => rw [rep.back,append,hi,rep.first,rep.back _ n,append]
      rw [Nat.pow_succ,Nat.mul_comm,rep.mul,h,ih _ _ (by simpa using l)]

def inv (k : Nat) (w : Tape) := rep w (5^k-1)

theorem inverse (w xs : Tape) (k : Nat) (l : xs.length=k) :
    act (w++inv k w) xs=xs ∧ act (inv k w++w) xs=xs := by
  have h := order w xs k l
  have a : 5^k-1+1=5^k := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have r : act (rep w (5^k-1+1)) xs=xs := by rw [a,h]
  exact ⟨r,by rw [inv,←rep.back];exact r⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Action
