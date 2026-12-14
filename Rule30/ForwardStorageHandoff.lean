import Rule30.ForwardStorageCore

/-!
The first two scans leave the next raw packet intact. A comparison
may now substitute either or both updated cells. The following two
scans broadcast exactly the value at the chosen address, including
in this comparison. All of the unconsumed stock survives.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan RingScan.Carry

def cursor (x : Tape) (i : Nat) : Two := ⟨state x i,state (scan x) i⟩

def prepare (x : Tape) := Loop.back cold (Loop.back cold x)

theorem segment (x : Tape) (i n : Nat) (q : Two) (a : cursor x i=q)
    (w : Tape) (b : ∀ j<n,x (i+j)=w j) : cursor x (i+n)=walk q w n := by
  induction n with
  | zero => exact a
  | succ n ih =>
    have h : cursor x (i+n+1)=(cursor x (i+n)).step (x (i+n)) := by
      rw [cursor,state,state];rfl
    rw [← Nat.add_assoc,h,ih (fun j t => b j (by omega)),b n (by omega),walk]

theorem scan_bit (x : Tape) (i : Nat) : scan x i=(cursor x (i+1)).a.bit := rfl

theorem second_bit (x : Tape) (i : Nat) : twice x i=(cursor x (i+1)).b.bit := rfl

theorem carry (x : Tape) (i : Nat) (s : Bool) (h : cursor x (i+1)=inlet s) :
    twice x i=s := by rw [second_bit,h];cases s <;> rfl

theorem changed (x : Tape) (i : Nat) (e : Pair) : read (write x i e) i=e := by
  rw [read,write,replace,replace,replace,if_neg (by omega),if_pos rfl,if_pos rfl]

theorem outside (x : Tape) (i : Nat) (e : Pair) (j : Nat) (p : j≠i+7) (q : j≠i+29) :
    write x i e j=x j := by rw [write,replace,if_neg q,replace,if_neg p]

theorem unchanged (x : Tape) (i : Nat) : write x i (read x i)=x := by
  funext j
  rw [write,replace,replace,read]
  split
  · subst j;rfl
  split
  · subst j;rfl
  rfl

structure Packet (x : Tape) (i : Nat) (s : Bool) (d : Pair) (y : Tape) : Prop where
  start : cursor x i=inlet s
  head : ∀ j<50,x (i+j)=raw d j
  body : Loop.drop x (i+50)=prepare y

variable {x y : Tape} {i : Nat} {s : Bool} {d : Pair}

theorem Packet.walks (p : Packet x i s d y) (j : Nat) (h : j≤50) :
    cursor x (i+j)=walk (inlet s) (raw d) j :=
  segment _ _ _ _ p.start _ (fun k u => p.head k (by omega))

theorem Packet.updated (p : Packet x i s d y) (j : Nat) (h : j<50) :
    twice x (i+j)=stored s d j := by
  rw [second_bit,Nat.add_assoc,p.walks _ (by omega)]
  exact (program s d).2.2.2 ⟨j,h⟩

theorem Packet.sample (p : Packet x i s d y) :
    read x i=d ∧ read (scan x) i=d ∧ read (twice x) i=toggle s d ∧
      twice x i=s ∧ twice x (i+49)=false := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [read,p.head _ (by decide),p.head _ (by decide)];rfl
  · rw [read,scan_bit,scan_bit,Nat.add_assoc,Nat.add_assoc,
      p.walks _ (by decide),p.walks _ (by decide),(program s d).2.1,(program s d).2.2.1]
  · rw [read,p.updated _ (by decide),p.updated _ (by decide)]
    exact (remembered s d).1
  · exact (p.updated 0 (by decide)).trans (remembered s d).2.1
  exact (p.updated _ (by decide)).trans (remembered s d).2.2

theorem Packet.exposed (p : Packet x i s d y) :
    Loop.drop (twice x) (i+50)=y := by
  have t := (p.walks 50 (Nat.le_refl _)).trans (program s d).1
  exact Loop.suffix (congrArg Two.b t) (Loop.suffix (congrArg Two.a t) p.body)

theorem Packet.spent (p : Packet x i s d y) (e : Pair) :
    Loop.drop (write (twice x) i e) (i+50)=y := by
  funext j
  rw [Loop.drop,outside _ _ _ _ (by omega) (by omega)]
  exact congrFun p.exposed j

theorem Packet.view (p : Packet x i s d y) (e : Pair) (j : Nat) (h : j<50) :
    write (twice x) i e (i+j)=write (stored s d) 0 e j := by
  simp [write,replace,p.updated j h]

theorem Packet.route (p : Packet x i s d y) (e : Pair) :
    let u := write (twice x) i e
    cursor u (i+50)=inlet (select s e) ∧
      twice u (i+38)=select s e ∧ twice u (i+49)=select s e := by
  let u := write (twice x) i e
  have a (l : Nat) (h : l≤50) :
      cursor u (i+l)=walk (cursor u i) (write (stored s d) 0 e) l :=
    segment _ _ _ _ rfl _ (fun j t => p.view e j (by omega))
  have b := (a 50 (Nat.le_refl _)).trans (reader s d e _).1
  refine ⟨b,?_,carry u (i+49) _ b⟩
  change twice u (i+38)=_
  rw [second_bit,Nat.add_assoc,a _ (by decide)]
  exact (reader s d e _).2

theorem Packet.transfer (p : Packet x i s d y) :
    cursor (twice x) (i+50)=inlet (select s (toggle s d)) ∧
    twice (twice x) (i+38)=select s (toggle s d) ∧
    twice (twice x) (i+49)=select s (toggle s d) := by
  have h := p.route (read (twice x) i)
  dsimp only at h
  rw [unchanged,p.sample.2.2.1] at h
  exact h

end Rule30.Twin.Dual.Storage
