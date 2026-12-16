import Rule30.ForwardLoomBraidRelaySafe

/-! An operation may change the width of a packet. The read needs
only five eastern continuation bits. The reset grows the packet by
six cells and is checked for all eight required continuation bits. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)

theorem act {o : Op} {x : Row} {n m k u v : Nat} (cmd : o.Present x)
    (input : Has x 0 n u) (bound : m+2*o.ticks≤o.width+(n+k))
    (proof : ∀e : Fin (2^k),test o n m u v e.val=true) :
    Has (o.turn x) 0 m v := by
  let tail (i : Nat) := x (0+↑n+i)
  have more := input.append (show Has x (0+↑n) k (pack tail k) by
    intro i l
    simp only [pack_bit,l,decide_true,Bool.true_and,tail])
  have all := Has.append cmd (j:=-(o.width:Int)) (by
    rw [show -(o.width:Int)+o.width=0 by omega]
    exact more : Has x (-(o.width:Int)+o.width) (n+k)
      (join 1 n u (pack tail k)))
  have result := (all.after o.ticks bound).replace
    (m:=m) (b:=v) (by omega) (proof ⟨pack tail k,pack_lt _ _⟩)
  intro i hi
  rw [result i hi,Op.turn]
  congr 1
  omega

def readRow (x : Row) := view (run x 17) (-6)
def resetRow (x : Row) := view (run x 12) (-10)
def next (x : Row) := view (run x 29) (-16)
def instruction (m : Mode) (b : Bool) (y : Row) := (readGate m).load ((rebuild b).load y)

variable {x y : Row} {d b s : Bool} {m : Mode}

theorem read (l : LeftEq x ((readGate m).load y)) (h : Holds x d b) :
    LeftEq (readRow x) y ∧ Block (readRow x) (live (m.eval d b)) := by
  obtain ⟨cmd,k⟩ := readied (safeRead m) l
  have eq : (readGate m).turn x=readRow x := by
    funext i
    cases m <;> change run x 17 (i+17-23)=run x 17 (-6+i) <;> congr 1 <;> omega
  rw [←eq]
  exact ⟨k,act (k:=5) cmd h (by cases m <;> decide) (reads _ _ _)⟩

theorem reset (l : LeftEq x ((rebuild s).load y)) (h : Block x (live d)) :
    LeftEq (resetRow x) y ∧ Holds (resetRow x) d s := by
  obtain ⟨cmd,k⟩ := readied (safeWrite s) l
  have eq : (rebuild s).turn x=resetRow x := by
    funext i
    change run x 12 (i+12-22)=run x 12 (-10+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,act (k:=8) cmd h (by change 15+2*12≤22+(9+8);decide) (writes _ _)⟩

theorem combine (z : Row) : resetRow (readRow z)=next z := by
  funext i
  rw [resetRow,readRow,view_run,view,view,next,view,←run_add]
  congr 1 <;> omega

theorem regenerate (l : LeftEq x (instruction m s y)) (h : Holds x d b) :
    LeftEq (next x) y ∧ Holds (next x) (m.eval d b) s := by
  obtain ⟨j,k⟩ := read (m:=m) (y:=(rebuild s).load y) l h
  rw [←combine]
  exact reset j k

end Rule30.ForwardLoom.Braid.Relay
