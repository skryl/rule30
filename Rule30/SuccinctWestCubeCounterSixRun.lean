import Rule30.SuccinctWestCubeCounterSixStep

/-! The six western sites lie at offsets −1 through −6 relative to
the original target. The first four make one revolution in four
epochs. The remaining pair can then be read as a fresh register. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
attribute [local irreducible] Rule30.run

def Holds (x : Row) (o : Int) (q : Bool) (m : Fin 64) :=
  (∀i : Nat,i<6 → x (o-1-↑i)=m.val.testBit i) ∧ PacketAt x o false true false q

theorem marks : ∀q m,
    (∀i : Fin 6,bit 256 (bundle (batch m)) i.val (lane q m)=m.val.testBit (5-i.val)) ∧
    (∀i : Fin 23,bit 256 (bundle (batch m)) (6+i.val) (lane q m)=
      (Four.edge false true false q).testBit i.val) := by
  decide +kernel

variable {x : Row} {o : Int} {q : Bool} {m : Fin 64}

theorem display (h : Holds x o q m) :
    View 29 x (o-6) 0 (bundle (batch m)) (lane q m) := by
  constructor
  · intro i l
    by_cases b : i<6
    · rw [show o-6+↑i=o-1-↑(5-i:Nat) by omega,h.1 _ (by omega)]
      exact (marks q m).1 ⟨i,b⟩
    have g := (marks q m).2 ⟨i-6,by omega⟩
    dsimp only at g
    rw [show 6+(i-6)=i by omega] at g
    rw [g,show o-6+↑i=o+↑(i-6:Nat) by omega,h.2.1 _ (by omega)]
  intro i
  rw [show o-6+↑(29:Nat)+↑i=o+↑(23:Nat)+↑i by omega,h.2.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem unpack (h : View 29 x (o-6) 0 (bundle (batch m)) (lane q m)) :
    Holds x o q m := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    have b := (marks q m).1 ⟨5-i,by omega⟩
    dsimp only at b
    rw [h.1 _ (by omega),show 5-(5-i)=i by omega,
      show o-6+↑(5-i:Nat)=o-1-↑i by omega] at b
    exact b
  · intro i l
    have b := (marks q m).2 ⟨i,l⟩
    dsimp only at b
    rw [h.1 _ (by omega),show o-6+↑(6+i:Nat)=o+↑i by omega] at b
    exact b
  intro i
  rw [show o+↑(23:Nat)+↑i=o-6+↑(29:Nat)+↑i by omega,h.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem period (h : Holds x o q m) :
    Holds (run x 137216) (o+137216) q (next q m) := by
  apply unpack
  rw [show o+137216-6=o-6+137216 by omega]
  exact advance (display h)

def cycle (q : Bool) (m : Fin 64) := next q (next q (next q (next q m)))

theorem round (h : Holds x o q m) :
    Holds (run x 548864) (o+548864) q (cycle q m) := by
  have z := period (period (period (period h)))
  rw [←run_add,←run_add,←run_add,
    show o+137216+137216+137216+137216=o+548864 by omega] at z
  exact z

def pack (a : Fin 16) (b : Fin 4) : Fin 64 := ⟨a.val+16*b.val,by omega⟩

def upper (q : Bool) (a : Fin 16) (b : Fin 4) : Fin 4 :=
  ⟨(cycle q (pack a b)).val/16,by omega⟩

theorem repeatTable : ∀q a b,cycle q (pack a b)=pack a (upper q a b) := by decide +kernel

theorem update {a : Fin 16} {b : Fin 4} (h : Holds x o q (pack a b)) :
    Holds (run x 548864) (o+548864) q (pack a (upper q a b)) := by
  rw [←repeatTable]
  exact round h

end Rule30.Succinct.West.Wave.Cube.Counter.Six
