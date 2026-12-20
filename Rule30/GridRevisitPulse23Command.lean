import Rule30.GridRevisitPulse23

/-!
Six 13-ray pieces give one whole extra pulse with one inverse scan. The
same three possible marker words suffice before and after every command.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

def word : Nat := 0x163a614c3e56d2ab9554
def piece (r : Nat) := (word >>> (13*r))%8192

def pre : Nat → Trace
  | 0 => []
  | 1 => lead
  | 2 => digits "12121212"
  | 3 => digits "121212121212"
  | 4 => digits "1212121212121212"
  | 5 => digits "02121212121212121212"
  | _ => hot::clock

private theorem sealed : ∀r : Fin 6,
    walk (pre r) (piece r).testBit 13 ++ lead=pre (r.val+1) ∧
    Repeat.manyBits (pre r) basic%2^13=piece r%2^13 := by
  decide +kernel

private theorem align (r : Fin 6) (i : Fin 13) :
    fillTrace (pre r) basic.testBit i.val=(piece r).testBit i.val := by
  have e := congrArg (fun z : Nat => z.testBit i.val) (sealed r).2
  simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using e

variable {x s : Tape} {n r k : Nat}

private theorem shift (h : Counts x n k) (w : Window x n 78 word.testBit) (l : r≤6) :
    ∃m, At x (n+13*r) (pre r ++ train clock (mark m) k) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨m,y⟩ := ih (by omega)
    obtain ⟨a,b⟩ := At.take y
    let i : Fin 6 := ⟨r,by omega⟩
    have z : Window x (n+13*r) 13 (piece i).testBit := by
      intro d hd
      rw [Nat.add_assoc,w _ (by omega)]
      change _=((word >>> (13*r))%2^13).testBit d
      rw [Nat.testBit_mod_two_pow,decide_eq_true hd,Bool.true_and,Nat.testBit_shiftRight]
    obtain ⟨q,g⟩ := transit b (z.cycle a (align i))
    have t := z.sweep a
    have len := (congrArg List.length t).symm.trans (Counter.size _ _ _)
    have v : At x (n+13*r+13) (walk (pre r) (piece i).testBit 13) := by
      unfold At
      rw [len]
      exact t
    have u := v.extend (b:=lead++train clock (mark q) k) (by rw [len];exact g)
    have e : walk (pre r) (piece i).testBit 13 ++ lead=pre (r+1) := (sealed i).1
    rw [←List.append_assoc,e] at u
    rw [show n+13*(r+1)=n+13*r+13 by omega]
    exact ⟨q,u⟩

theorem gain (h : Counts x n k) (w : Window x n 78 word.testBit) :
    ∃m, At x (n+78) ([hot]++train clock (mark m) (k+1)) := by
  obtain ⟨m,b⟩ := shift h w (r:=6) (by decide)
  exact ⟨m,b⟩

inductive Op where
  | add | hold | sub
  deriving DecidableEq

def Op.width : Op → Nat
  | .add => 78
  | _ => 13

def Op.fee : Op → Trace
  | .add => [hot]
  | .hold => lead
  | .sub => lead++clock

def Op.source : Op → Nat
  | .add => word
  | _ => basic

def Op.valid : Op → Nat → Prop
  | .sub,j => 0<j
  | _,_ => True

def Op.act : Op → Nat → Nat
  | .add,j => j+1
  | .hold,j => j
  | .sub,j => j-1

def Op.block (o : Op) (s : Tape) :=
  Rec.concat o.source.testBit o.width (fillTrace o.fee s)

variable {o : Op}

theorem Op.signal (h : Counts x n k) (w : Window x n o.width o.source.testBit)
    (e : o.valid k) :
    ∃m, At x (n+o.width) (o.fee++train clock (mark m) (o.act k)) := by
  cases o with
  | add => exact gain h w
  | hold =>
    obtain ⟨m,t⟩ := h
    exact transit t w
  | sub =>
    obtain ⟨m,t⟩ := h
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ e)
    | succ j =>
      obtain ⟨m,t⟩ := transit t w
      refine ⟨m,?_⟩
      rw [fee,List.append_assoc]
      exact t

theorem Op.run (h : Counts x n k) (d : drop x n=o.block s) (e : o.valid k) :
    Counts (passes x o.fee.length) (n+o.width) (o.act k) ∧
    drop (passes x o.fee.length) (n+o.width)=s := by
  have w : Window x n o.width o.source.testBit := fun i hi => (congrFun d i).trans (if_pos hi)
  obtain ⟨m,y⟩ := Op.signal h w e
  obtain ⟨u,v⟩ := At.take y
  exact ⟨⟨m,v⟩,Profile.restore _ u (by rw [Rec.split,d,block,Rec.tail])⟩

end Rule30.Grid.Revisit.Pulse23
