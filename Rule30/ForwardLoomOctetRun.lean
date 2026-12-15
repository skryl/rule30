import Rule30.ForwardLoomOctetRead

/-! Every turn consumes a word of 18 cells in ten ordinary ticks.
The new pin advances eight sites west. The whole western control
is determined by the masks alone before the initial bit is chosen. -/
namespace Rule30.ForwardLoom.Octet
open Routing.Op (LeftEq Pins preserve readied act)

abbrev Program := Nat → Bool
def view (x : Row) (a : Int) : Row := fun i => x (a+i)
def origin (k : Nat) : Int := -8*↑k
def frame (x : Row) (k : Nat) := view (run x (10*k)) (origin k)
def pin (x : Row) (k : Nat) := frame x k 0

def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => (cmd (p n)).load (build p (n+1) k)
def deck (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/18+1) j else false
def board (p : Program) (b : Bool) : Row := fun j =>
  if j<0 then deck p 0 j else (packet empty b).testBit j.toNat

structure Station (x : Row) (p : Program) (n : Nat) : Prop where
  base : LeftEq x (deck p n)
  block : ∃r b, Block x r b

variable {x y : Row} {p : Program} {r : Index} {b : Bool} {n k : Nat}

theorem stable (p : Program) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤18*↑a) (v : -j≤18*↑d) :
    build p n a j=build p n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [build,build]
      have h : Pins (build p (n+1) a) (18*min a d) (build p (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply preserve (safe (p n)) h j _ l
      change -↑(18+18*min a d : Nat)≤j
      omega

theorem installed (p : Program) (n : Nat) :
    LeftEq (deck p n) ((cmd (p n)).load (deck p (n+1))) := by
  intro j l
  rw [deck,if_pos l,build]
  have h : Pins (build p (n+1) ((-j).toNat/18))
      (18*((-j).toNat/18)) (deck p (n+1)) := by
    intro a u v
    rw [deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply preserve (safe (p n)) h j _ l
  change -↑(18+18*((-j).toNat/18) : Nat)≤j
  omega

theorem start (p : Program) (b : Bool) : Station (board p b) p 0 := by
  refine ⟨fun i l => if_pos l,empty,b,?_⟩
  intro i _
  simp [board,show ¬((i:Int)<0) by omega]

theorem view_run (x : Row) (a : Int) (t : Nat) :
    run (view x a) t=view (run x t) a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,run,ih,Rule30.step,view,view,view,view,Rule30.step]
    congr 2 <;> omega

theorem first (x : Row) : frame x 0=x := by
  funext i
  simp [frame,view,origin,run]

theorem add (x : Row) (k h : Nat) : frame x (k+h)=frame (frame x k) h := by
  funext i
  rw [frame,frame,frame,Nat.mul_add,run_add,view_run,view,view,view,origin,origin,origin]
  congr 1;omega

theorem action (l : LeftEq x (deck p n)) (g : Block x r b) :
    LeftEq (frame x 1) (deck p (n+1)) ∧
      Block (frame x 1) (advance r b) (b ^^ p n) := by
  obtain ⟨a,v⟩ := readied (safe (p n)) (l.trans (installed p n))
  have e : (cmd (p n)).turn x=frame x 1 := by
    funext i
    change run x 10 (i+10-18)=run x 10 (-8+i)
    congr 1;omega
  have w := act (safe (p n)) a g (step r b (p n))
  rw [e] at w v
  exact ⟨v,w⟩

theorem Station.next (g : Station x p n) : Station (frame x 1) p (n+1) := by
  obtain ⟨r,b,h⟩ := g.block
  obtain ⟨a,w⟩ := action g.base h
  exact ⟨a,_,_,w⟩

theorem Station.after (g : Station x p n) (k : Nat) : Station (frame x k) p (n+k) := by
  induction k with
  | zero => rw [first];exact g
  | succ k ih => rw [add];exact ih.next

end Rule30.ForwardLoom.Octet
