import Rule30.ForwardLoomBraidBeam110Gate

/-! All three incoming cells can be assigned together at one time.
One ordinary initial tick can supply all possible triples using a
NOR gate and two inverters on four freely chosen cells. -/
namespace Rule30.ForwardLoom.Braid.Beam110
open Routing.Op (LeftEq readied)
open Chain110 (inject rewrite)
open Packet (Has)

def next (x : Row) := view (run x 17) (-13)
def pins (x : Row) (r : Data) := edit (edit (edit x 11 r.a) 7 r.b) 1 r.c
def read (x : Row) : Data := ⟨x 11,x 7,x 1⟩

variable {x y : Row} {s : Data} {u : Mode} {d : Bool}

theorem Holds.readout (h : Holds x s) : read x=s := by
  have g : ∀a b c : Bool,
      let w := stored ⟨a,b,c⟩
      Data.mk (w.testBit 11) (w.testBit 7) (w.testBit 1)=⟨a,b,c⟩ := by
    intro a b c;cases a <;> cases b <;> cases c <;> rfl
  have f (i : Nat) (l : i<12) : x i=(stored s).testBit i := by
    simpa using (h i l).symm
  rw [read,show x 11=_ from f 11 (by decide),show x 7=_ from f 7 (by decide),
    show x 1=_ from f 1 (by decide)]
  exact g _ _ _

theorem Holds.set (h : Holds x s) (r : Data) : Holds (pins x r) r := by
  have z := inject (i:=1) (inject (i:=7) (inject (i:=11) h r.a) r.b) r.c
  have g : ∀a b c u v w : Bool,
      rewrite (rewrite (rewrite (stored ⟨a,b,c⟩) 11 u) 7 v) 1 w=stored ⟨u,v,w⟩ := by
    decide +kernel
  rw [show rewrite (rewrite (rewrite (stored s) 11 r.a) 7 r.b) 1 r.c=stored r from
    g _ _ _ _ _ _] at z
  exact z

theorem regenerate (l : LeftEq x ((op u d).load y)) (h : Holds x s) :
    LeftEq (next x) y ∧ Holds (next x) (u.step s d) := by
  obtain ⟨cmd,k⟩ := readied (safe u d) l
  have eq : (op u d).turn x=next x := by
    funext i
    change run x 17 (i+17-30)=run x 17 (-13+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,Relay.act (k:=4) cmd h (by change 12+2*17≤30+(12+4);decide)
    (table u s.a s.b s.c d)⟩

theorem produce {a b c f : Bool} (l : LeftEq x (producer.load y))
    (h : Has x 0 13 (source a b c f)) :
    LeftEq (run x 1) y ∧ Holds (run x 1) (generated a b c f) := by
  obtain ⟨cmd,k⟩ := readied safeProducer l
  have eq : producer.turn x=run x 1 := by
    funext i
    change run x 1 (i+1-1)=run x 1 i
    congr 1
    omega
  rw [←eq]
  exact ⟨k,Relay.act (k:=0) cmd h (by change 12+2*1≤1+(13+0);decide)
    (sourceTable a b c f)⟩

theorem substitute (l : LeftEq x ((op u d).load y)) (h : Holds x s) (r : Data) :
    LeftEq (next (pins x r)) y ∧ Holds (next (pins x r)) (u.step r d) := by
  refine regenerate ?_ (h.set r)
  intro i a
  rw [pins,edit,if_neg (by omega),edit,if_neg (by omega),edit,if_neg (by omega)]
  exact l i a

theorem closure (a b c : Bool) : generated (!a) false (!b) (!c)=⟨a,b,c⟩ := by
  simp [generated]

end Rule30.ForwardLoom.Braid.Beam110
