import Rule30.ForwardLoomBraidPulse110Gate

/-! Both commands preserve common future controls after arbitrary
substitution of all three physical data cells. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Routing.Op (LeftEq readied)
open Chain110 (inject rewrite)
open Packet (Has)

def next (x : Row) := view (run x 18) (-9)
def pins (x : Row) (r : Data) := edit (edit (edit x 7 r.a) 5 r.b) 4 r.c
def read (x : Row) : Data := ⟨x 7,x 5,x 4⟩

variable {x y : Row} {s : Data} {u : Bool}

theorem Holds.readout (h : Holds x s) : read x=s := by
  have g : ∀a b c : Bool,
      let w := stored ⟨a,b,c⟩
      Data.mk (w.testBit 7) (w.testBit 5) (w.testBit 4)=⟨a,b,c⟩ := by
    intro a b c;cases a <;> cases b <;> cases c <;> rfl
  have f (i : Nat) (l : i<8) : x i=(stored s).testBit i := by
    simpa using (h i l).symm
  rw [read,show x 7=_ from f 7 (by decide),show x 5=_ from f 5 (by decide),
    show x 4=_ from f 4 (by decide)]
  exact g _ _ _

theorem Holds.set (h : Holds x s) (r : Data) : Holds (pins x r) r := by
  have z := inject (i:=4) (inject (i:=5) (inject (i:=7) h r.a) r.b) r.c
  have g : ∀a b c u v w : Bool,
      rewrite (rewrite (rewrite (stored ⟨a,b,c⟩) 7 u) 5 v) 4 w=stored ⟨u,v,w⟩ := by
    decide +kernel
  rw [show rewrite (rewrite (rewrite (stored s) 7 r.a) 5 r.b) 4 r.c=stored r from
    g _ _ _ _ _ _] at z
  exact z

theorem regenerate (l : LeftEq x ((op u).load y)) (h : Holds x s) :
    LeftEq (next x) y ∧ Holds (next x) (step u s) := by
  obtain ⟨cmd,k⟩ := readied (safe u) l
  have eq : (op u).turn x=next x := by
    funext i
    change run x 18 (i+18-27)=run x 18 (-9+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,Relay.act (k:=9) cmd h (by change 8+2*18≤27+(8+9);decide)
    (table u s)⟩

theorem substitute (l : LeftEq x ((op u).load y)) (h : Holds x s) (r : Data) :
    LeftEq (next (pins x r)) y ∧ Holds (next (pins x r)) (step u r) := by
  refine regenerate ?_ (h.set r)
  intro i a
  rw [pins,edit,if_neg (by omega),edit,if_neg (by omega),edit,if_neg (by omega)]
  exact l i a

end Rule30.ForwardLoom.Braid.Pulse110
