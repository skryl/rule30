import Rule30.MovingReelThreadPairPort

/-!
Two bits circulate on alternating blocks. The schedule d marks
optional diagnostic flips of the transmitted bit. The ordinary
orbit is the special case in which d is always false.
-/
namespace Rule30.MovingReel.ThreadPair
open ForwardLoom.Braid (view view_run)

abbrev Plan := Nat → Bool
def plain : Plan := fun _=>false
def carry (z : Row) (d : Plan) : Nat → Row
  | 0 => z
  | n+1 => move (carry z d n) (d n)

def bits (a b : Bool) (d : Plan) : Nat → Bool × Bool
  | 0 => (a,b)
  | n+1 => ((bits a b d n).2,(bits a b d n).1 ^^ d n)

def position (k : Nat) : Int := -18*↑k
def block (z : Row) (k : Nat) := view (run z (39*k)) (position k)
def value (a b : Bool) (n : Nat) := if n%2=0 then a else b

variable {z : Row} {a b : Bool}

theorem Ready.fifo (h : Ready z a b) (d : Plan) (n : Nat) :
    Ready (carry z d n) (bits a b d n).1 (bits a b d n).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [carry,bits];exact ih.send _

theorem Ready.feedback (h : Ready z a b) (d : Plan) (n : Nat) :
    let u := carry z d n
    run u 7 0=(!(u (-1))) ∧ run u 8 (-1)=u (-1) ∧
    carry z d (n+2) (-1)=(run u 8 (-1) ^^ d n) := by
  have f := (h.fifo d n).read
  have e := (h.fifo d (n+2)).read.1
  rw [bits,bits] at e
  dsimp only
  rw [f.1,f.2.1,f.2.2,e]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.two (h : Ready z a b) (c d : Bool) :
    Ready (move (move z c) d) (a ^^ c) (b ^^ d) := (h.send c).send d

theorem motion (z : Row) (n : Nat) : carry z plain n=block z n := by
  induction n with
  | zero => simp [carry,block,position,show view z 0=z by funext j;simp [view],run]
  | succ n ih =>
    funext j
    rw [carry,ih,move,if_neg (by simp [plain]),block,block,view_run,view,view,view,
      Nat.mul_succ,←run_add]
    congr 1;unfold position;omega

theorem order (a b : Bool) (n : Nat) :
    bits a b plain n=(value a b n,value a b (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bits,ih]
    simp [plain,value,show (n+1+1)%2=n%2 by omega]

theorem Ready.recur (h : Ready z a b) (n : Nat) :
    Ready (block z n) (value a b n) (value a b (n+1)) := by
  have f := h.fifo plain n
  rw [motion,order] at f
  exact f

theorem Ready.ports (h : Ready z a b) (n : Nat) :
    run z (39*n) (position n-1)=value a b n ∧
    run z (39*n+7) (position n)=(!(value a b n)) ∧
    run z (39*n+8) (position n-1)=value a b n := by
  obtain ⟨q,s,t⟩ := (h.recur n).read
  rw [block,view_run,view,←run_add,Int.add_zero] at s
  rw [block,view_run,view,←run_add] at t
  exact ⟨q,s,t⟩

theorem orbit (a b : Bool) (n : Nat) :
    run (seed a b) (95+39*n) (-44-18*(n:Int))=value a b n ∧
    run (seed a b) (102+39*n) (-43-18*(n:Int))=(!(value a b n)) ∧
    run (seed a b) (103+39*n) (-44-18*(n:Int))=value a b n := by
  have h := (startRow a b).ports n
  rw [base,view_run,view_run,view_run,view,view,view,←run_add,←run_add,←run_add,
    show (-43:Int)+(position n-1)= -44-18*(n:Int) by unfold position;omega,
    show (-43:Int)+position n= -43-18*(n:Int) by unfold position;omega,
    show 95+(39*n+7)=102+39*n by omega,show 95+(39*n+8)=103+39*n by omega] at h
  exact h

end Rule30.MovingReel.ThreadPair
