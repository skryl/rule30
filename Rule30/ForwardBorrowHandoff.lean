import Rule30.ForwardBorrowCore

/-!
An ordinary packet writes one cell, writes the opposite cell, then
uses the value from the first write. The last transition works for
every replacement of the two loaded cells. It protects the entire
unused suffix and stores an invertible update on those same cells.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan RingScan.Carry
open Storage (select)

def cursor (x : Tape) (i : Nat) : Four := ⟨state x i,track (scan x) i⟩

def prepare (x : Tape) :=
  Loop.back warm (Loop.back hot (Loop.back warm (Loop.back hot x)))

theorem segment (x f : Tape) (i n : Nat) (c : Four) (a : cursor x i=c)
    (w : ∀ j<n,x (i+j)=f j) : cursor x (i+n)=walk c f n := by
  induction n with
  | zero => exact a
  | succ n ih =>
    have h : cursor x (i+n+1)=(cursor x (i+n)).step (x (i+n)) := by
      rw [cursor,state,Loop.moves];rfl
    rw [← Nat.add_assoc,h,ih (fun j t => w j (by omega)),w n (by omega),walk]

theorem third (x : Tape) (i : Nat) : passes x 3 i=(cursor x (i+1)).q.y.bit := rfl

theorem boundary (x : Tape) (i : Nat) (s z : Bool)
    (a : track x i=root s z) (w : ∀ j<22,x (i+j)=pre j) :
    track x (i+22)=lower s ∧ cursor (passes x 3) (i+22)=higher s := by
  refine ⟨(Loop.movement _ _ _ _ _ a w).trans (align s z).1,?_⟩
  refine (segment _ (preOut s) _ _ _ rfl ?_).trans (sync s _)
  intro j h
  rw [Loop.last_bit,Nat.add_assoc,Loop.movement x pre _ _ _ a (fun k u => w k (by omega))]
  exact (align s z).2 ⟨j,h⟩

theorem changed (x : Tape) (i : Nat) (e : Pair) : read (write x i e) i=e := by
  rw [read,write,replace,replace,replace,if_neg (by omega),if_pos rfl,if_pos rfl]

theorem outside (x : Tape) (i : Nat) (e : Pair) (j : Nat) (p : j≠i) (q : j≠i+14) :
    write x i e j=x j := by rw [write,replace,if_neg q,replace,if_neg p]

theorem unchanged (x : Tape) (i : Nat) : write x i (read x i)=x := by
  funext j
  rw [write,replace,replace,read]
  split
  · subst j;rfl
  split
  · subst j;rfl
  rfl

theorem prior (x : Tape) (i : Nat) (e : Pair) : cursor (write x i e) i=cursor x i := by
  have eq (y : Tape) (a : ∀ j<i,y j=x j) : cursor y (0+i)=walk ⟨cold,empty⟩ x i :=
    segment _ _ _ _ _ rfl (fun j t => by rw [Nat.zero_add,a _ t])
  simpa only [Nat.zero_add] using (eq (write x i e) (fun j t =>
    outside x i e j (by omega) (by omega))).trans (eq x (fun _ _ => rfl)).symm

structure Output (x : Tape) (i : Nat) (s : Bool) (e : Pair) : Prop where
  marker : x (i-1)=s
  data : read x i=update s e
  flag : x (i+42)=select s e
  sent : x (i+53)=select s e

structure Packet (x : Tape) (i : Nat) (s : Bool) (d : Pair) (y : Tape) : Prop where
  positive : 0<i
  enter : track x i=lower s
  control : cursor (passes x 3) i=higher s
  head : ∀ j<54,x (i+j)=raw d j
  body : Loop.drop x (i+54)=prepare y

variable {x y : Tape} {i : Nat} {s : Bool} {d : Pair}

theorem Packet.walks (p : Packet x i s d y) (j : Nat) (a : j≤54) :
    track x (i+j)=Loop.walks (lower s) (raw d) j :=
  Loop.movement _ _ _ _ _ p.enter (fun k t => p.head k (by omega))

theorem Packet.contents (p : Packet x i s d y) (j : Nat) (a : j<54) :
    passes x 3 (i+j)=loaded s d j := by
  rw [Loop.last_bit,Nat.add_assoc,p.walks _ (by omega)]
  exact (program s d).2.2.2 ⟨j,a⟩

theorem Packet.sample (p : Packet x i s d y) :
    read x i=invert d ∧ read (passes x 2) i=interim s d ∧ passes x 2 (i+2)=s ∧
    read (passes x 3) i=d ∧ passes x 3 (i+1)=s := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have t : x i=raw d 0 := p.head 0 (by decide)
    rw [read,t,p.head 14 (by decide)];rfl
  · rw [read,Loop.previous_bit,Loop.previous_bit,Nat.add_assoc,
      p.walks _ (by decide),p.walks _ (by decide)]
    exact (program s d).2.1
  · rw [Loop.previous_bit,Nat.add_assoc,p.walks _ (by decide)]
    exact (program s d).2.2.1
  · have t : passes x 3 i=loaded s d 0 := p.contents 0 (by decide)
    rw [read,t,p.contents 14 (by decide)]
    exact (values s d).1
  exact (p.contents 1 (by decide)).trans (values s d).2

theorem Packet.view (p : Packet x i s d y) (e : Pair) (j : Nat) (a : j<54) :
    write (passes x 3) i e (i+j)=write (loaded s d) 0 e j := by
  simp [write,replace,p.contents j a]

theorem Packet.route (p : Packet x i s d y) (e : Pair) :
    let u := write (passes x 3) i e
    Output (passes u 3) i s e ∧
    (∃ z,track (scan u) (i+54)=root (select s e) z) ∧ Loop.drop (scan u) (i+54)=y := by
  let u := write (passes x 3) i e
  have a : cursor u i=higher s := (prior _ _ _).trans p.control
  have w (k : Nat) (b : k≤54) :
      cursor u (i+k)=walk (higher s) (write (loaded s d) 0 e) k :=
    segment _ _ _ _ _ a (fun j t => p.view e j (by omega))
  have r := reader s d e
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · have := p.positive
    change passes u 3 (i-1)=s
    rw [third,show i-1+1=i by omega,a];cases s <;> rfl
  · change read (passes u 3) i=_
    rw [read,third,third,Nat.add_assoc,w _ (by decide),w _ (by decide)]
    exact r.2.2.1
  · change passes u 3 (i+42)=_
    rw [third,Nat.add_assoc,w _ (by decide)]
    exact r.2.2.2.1
  · change passes u 3 (i+53)=_
    rw [third,Nat.add_assoc,w _ (by decide)]
    exact r.2.2.2.2
  · have q := congrArg Four.q (w 54 (by decide))
    rcases r.2.1 with h | h
    · exact ⟨false,q.trans h⟩
    exact ⟨true,q.trans h⟩
  have f := (p.walks 54 (by decide)).trans (program s d).1
  have t : Loop.drop (passes x 3) (i+54)=Loop.back hot y :=
    Loop.suffix (congrArg Triple.z f)
      (Loop.suffix (congrArg Triple.y f) (Loop.suffix (congrArg Triple.x f) p.body))
  refine Loop.suffix ((congrArg Four.a (w 54 (by decide))).trans r.1) ?_
  funext j
  rw [Loop.drop,outside _ _ _ _ (by omega) (by omega)]
  exact congrFun t j

theorem Packet.transfer (p : Packet x i s d y) :
    Output (passes x 6) i s d ∧
    (∃ z,track (passes x 4) (i+54)=root (select s d) z) ∧
      Loop.drop (passes x 4) (i+54)=y := by
  have a := p.route (read (passes x 3) i)
  dsimp only at a
  rw [unchanged,p.sample.2.2.2.1] at a
  exact a

end Rule30.Twin.Dual.Borrow
