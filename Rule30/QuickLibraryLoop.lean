import Rule30.QuickLibraryCarrier

/-!
The same addressing and write rules apply at every return. The
physical control for a periodic program comes from one finite driver.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail)
open FiniteDriver (Machine)

abbrev Tape := Nat → Bool

def Wired (p : Tape) (r : Nat → Rail) :=
  ∀ i, r i=(command (p i)).run (r (i+1))

def chain (p : Tape) (i : Nat) : Nat → Machine
  | 0 => Machine.identity
  | n+1 => (command (p i)).comp (chain p (i+1) n)

theorem layer (p : Tape) (i n : Nat) (r : Rail) :
    (chain p i (n+1)).run r=(command (p i)).run ((chain p (i+1) n).run r) :=
  Machine.combine _ _ _

private theorem join (p : Tape) (i n : Nat) (r : Rail) :
    (chain p i (n+1)).run r=(chain p i n).run ((command (p (i+n))).run r) := by
  induction n generalizing i with
  | zero => rw [layer,Nat.add_zero];rfl
  | succ n ih =>
    rw [layer,ih,layer p i n,show i+1+n=i+(n+1) by omega]

private theorem delayed (p : Tape) (i n : Nat) : (chain p i (n+1)).delayed :=
  fun _ _ => rfl

def rail (p : Tape) (n i : Nat) := (chain p i (n+1)).source

private theorem source {m : Machine} (d : m.delayed) {r : Rail} (h : m.run r=r) :
    m.source=r := by
  have q (i : Nat) : m.history r i=m.feedback i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have z := congrFun h i
      rw [Machine.run,d,ih] at z
      rw [Machine.history,ih,←z];rfl
  funext i
  have z := congrFun h i
  rw [Machine.run,d,q] at z
  exact z

theorem connected {p : Tape} {n : Nat} (h : ∀ i,p (i+(n+1))=p i) :
    Wired p (rail p n) := by
  intro i
  have s : (chain p (i+1) (n+1)).run (rail p n (i+1))=rail p n (i+1) :=
    Machine.fixed _ (delayed _ _ _)
  rw [join,show i+1+n=i+(n+1) by omega,h] at s
  apply source (delayed _ _ _)
  rw [layer,s]

def frame (z : Row) (i : Nat) := here (run z (90*i)) (-7*↑i)

theorem next (z : Row) (i : Nat) : frame z (i+1)=here (run (frame z i) 90) (-7) := by
  rw [frame,Nat.mul_succ,run_add,frame,translated,twice,
    show (-7:Int)*↑(i+1)= -7*↑i+ -7 by omega]

def value (p : Tape) (i : Nat) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => nand (value p i v k) (p (i+k))

def Running (p : Tape) (r : Nat → Rail) (i : Nat) (v : Bool) (z : Row) :=
  ∀ k, ready (frame z k) (r (i+k)) (value p i v k)

variable {p : Tape} {r : Nat → Rail} {i : Nat} {v : Bool} {z : Row}

theorem running (w : Wired p r) (h : ready z (r i) v) : Running p r i v z := by
  intro k
  induction k with
  | zero =>
    rw [show frame z 0=z by funext j;simp [frame,here,Rule30.run]]
    exact h
  | succ k ih =>
    rw [w] at ih
    rw [next,show i+(k+1)=i+k+1 by omega]
    exact (cycle ih).2.2

theorem Running.readout (h : Running p r i v z) (w : Wired p r) (k : Nat) :
    let u := frame z k
    u 17=value p i v k ∧ run u 12 15=value p i v k ∧
      Return (run u 12) (value p i v k) (p (i+k)) := by
  have q := h k
  rw [w] at q
  exact ⟨q.site.2,(cycle q).1,(cycle q).2.1⟩

theorem Running.comparison (h : Running p r i v z) (w : Wired p r) (k : Nat) (a : Bool) :
    let u := put (run (frame z k) 12) a
    Return u a (p (i+k)) ∧
    Running p r (i+k+1) (nand a (p (i+k))) (here (run u 78) (-7)) := by
  have q := h k
  rw [w] at q
  exact ⟨((latch q).2 a).1,running w ((latch q).2 a).2⟩

def invertAll : Tape := fun _ => true

private theorem parity (i : Nat) (v : Bool) (j : Nat) :
    value invertAll i (!v) j=(!value invertAll i v j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [value,nand,ih,invertAll]

theorem Running.persistent (h : Running invertAll r i v z) (w : Wired invertAll r)
    (k j : Nat) :
    let u := run (frame z k) 12
    let a := value invertAll i v k
    let y := put u (!a)
    run y 39 14=(!run u 39 14) ∧
    run y (78+90*j) (10-7*↑j)=(!run u (78+90*j) (10-7*↑j)) := by
  let u := run (frame z k) 12
  let a := value invertAll i v k
  have f : u 15=a := (h.readout w k).2.1
  have g := h.comparison w k a
  rw [unchanged f] at g
  have c := h.comparison w k (!a)
  refine ⟨c.1.address.trans (congrArg Bool.not g.1.address.symm),?_⟩
  have read (y : Row) : frame (here (run y 78) (-7)) j 17=run y (78+90*j) (10-7*↑j) := by
    rw [frame,translated,here,here,run_add,show (-7:Int)+(-7*↑j+17)=10-7*↑j by omega]
  have r1 := (c.2 j).site.2
  have r2 := (g.2 j).site.2
  rw [read] at r1 r2
  have e : nand (!a) (invertAll (i+k))=(!nand a (invertAll (i+k))) := by simp [nand,invertAll]
  rw [e,parity] at r1
  exact r1.trans (congrArg Bool.not r2.symm)

end Rule30.Quick.Seven.Library.Carrier
