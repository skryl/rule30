import Rule30.SuccinctWestCubeCounterLoop

/-! Two independent register bits, one on each of the rays immediately
west of the four-input section. Each return adds a fixed amount modulo
four and leaves the four-input section and its entire eastern half ready
for the next operation. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter
open Plan.Packed
open Four (lane)
set_option Elab.async false
set_option maxHeartbeats 4000000
attribute [local irreducible] Rule30.run

def PacketAt (x : Row) (o : Int) (u v e q : Bool) :=
  Transport.View 23 25 x o (Four.edge u v e q)

def Holds (x : Row) (o : Int) (u v e q : Bool) (m : Fin 4) :=
  x (o-1)=m.val.testBit 0 ∧ x (o-2)=m.val.testBit 1 ∧ PacketAt x o u v e q

theorem marks : ∀u v e q,∀m : Fin 4,
    bit 256 (head m) 1 (lane u v e q)=m.val.testBit 0 ∧
    bit 256 (head m) 0 (lane u v e q)=m.val.testBit 1 := by decide +kernel

variable {x : Row} {o : Int} {u v e q : Bool} {m : Fin 4}

theorem display (h : Holds x o u v e q m) :
    View 25 x (o-2) 0 (bundle m) (lane u v e q) := by
  have j := (Four.lanes u v e q).1
  have a := marks u v e q m
  constructor
  · intro i l
    rw [bundle]
    by_cases b : i<2
    · rw [join_left j b]
      have w : i=0 ∨ i=1 := by omega
      rcases w with rfl|rfl
      · rw [a.2,show o-2+↑(0:Nat)=o-2 by omega,h.2.1]
      rw [a.1,show o-2+↑(1:Nat)=o-1 by omega,h.1]
    rw [join_right (by omega),show o-2+↑i=o+↑(i-2:Nat) by omega,h.2.2.1 _ (by omega)]
    exact (Four.lanes u v e q).2 ⟨i-2,by omega⟩
  intro i
  rw [show o-2+↑(25:Nat)+↑i=o+↑(23:Nat)+↑i by omega,h.2.2.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem unpack (h : View 25 x (o-2) 0 (bundle m) (lane u v e q)) :
    Holds x o u v e q m := by
  have j := (Four.lanes u v e q).1
  have a := marks u v e q m
  have b := h.1 1 (by decide)
  have c := h.1 0 (by decide)
  rw [bundle,join_left j (by decide),a.1,show o-2+↑(1:Nat)=o-1 by omega] at b
  rw [bundle,join_left j (by decide),a.2,show o-2+↑(0:Nat)=o-2 by omega] at c
  refine ⟨b.symm,c.symm,?_,?_⟩
  · intro i l
    have t := h.1 (i+2) (by omega)
    rw [bundle,join_right (by omega),Nat.add_sub_cancel,show o-2+↑(i+2:Nat)=o+↑i by omega] at t
    exact t.symm.trans ((Four.lanes u v e q).2 ⟨i,l⟩)
  intro i
  rw [show o+↑(23:Nat)+↑i=o-2+↑(25:Nat)+↑i by omega,h.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem period (h : Holds x o u v e q m) :
    Holds (run x 137216) (o+137216) u v e q (add m (charge u v e q)) := by
  apply unpack
  rw [show o+137216-2=o-2+137216 by omega]
  exact advance (display h)

theorem add_twice (m : Fin 4) (a b : Nat) : add (add m a) b=add m (a+b) := by
  apply Fin.ext
  unfold add
  simp only
  omega

theorem count (h : Holds x o u v e q m) (n : Nat) :
    Holds (run x (137216*n)) (o+↑(137216*n:Nat)) u v e q (add m (charge u v e q*n)) := by
  induction n with
  | zero =>
    have g : add m 0=m := Fin.ext (by unfold add;simp;omega)
    rw [Nat.mul_zero,Nat.mul_zero,g,Rule30.run,Int.natCast_zero,Int.add_zero]
    exact h
  | succ n ih =>
    have b := period ih
    rw [←run_add,add_twice,show 137216*n+137216=137216*(n+1) by omega,
      show o+↑(137216*n:Nat)+137216=o+↑(137216*(n+1):Nat) by omega,
      ←Nat.mul_succ] at b
    exact b

theorem increment (h : Holds x o false true false q m) (n : Nat) :
    Holds (run x (137216*n)) (o+↑(137216*n:Nat)) false true false q (add m n) := by
  have a := count h n
  rw [show charge false true false q=1 by cases q <;> decide,Nat.one_mul] at a
  exact a

end Rule30.Succinct.West.Wave.Cube.Counter
