import Rule30.SuccinctWestCubeAlarm

/-! Three extra rays permit a delayed check of the independent
fourth operand. The earlier product still occupies the eastern
sixteen rays, regardless of that operand. -/
namespace Rule30.Succinct.West.Wave.Cube
open Transport
set_option Elab.async false
set_option maxHeartbeats 2500000
attribute [local irreducible] Rule30.run

theorem drop {x : Row} {s n m a b : Nat} {o : Int}
    (h : View (n+m) s x o a) (e : ∀i : Fin m,a.testBit (n+i.val)=b.testBit i.val) :
    View m s x (o+↑n) b := by
  constructor
  · intro i l
    rw [show o+↑n+↑i=o+↑(n+i:Nat) by omega,h.1 _ (by omega)]
    exact e ⟨i,l⟩
  intro i
  rw [show o+↑n+↑m=o+↑(n+m:Nat) by omega]
  exact h.2 i

namespace Four

def seed (u v e q : Bool) : Nat :=
  0x48e87e ^^^ (0xac50*u.toNat) ^^^ (0x8212a0*v.toNat) ^^^
    (0x2250100*e.toNat) ^^^ (0xb*q.toNat)

def change (u v e q : Bool) (i : Nat) :=
  if (0xac50:Nat).testBit i then !u
  else if (0x8212a0:Nat).testBit i then !v
  else if (0x2250100:Nat).testBit i then !e
  else if (0xb:Nat).testBit i then !q
  else false

theorem literals : ∀u v e q,∀i : Fin 26,
    (seed u v e q).testBit i.val=(pattern 4 2 ↑i.val ^^ change u v e q i.val) := by
  decide +kernel

theorem disjoint :
    (0xac50:Nat) &&& 0x8212a0=0 ∧ (0xac50:Nat) &&& 0x2250100=0 ∧
    (0x8212a0:Nat) &&& 0x2250100=0 ∧
    ((0xac50:Nat) ||| 0x8212a0 ||| 0x2250100) &&& 0xb=0 := by decide

def Ready (x : Row) (k : Nat) (u v e q : Bool) :=
  View 26 25 x (left k-10) (seed u v e q)

def put (k : Nat) (u v e q : Bool) (x : Row) : Row := fun i =>
  if left k-10≤i ∧ i<left k+16 then stock i ^^ change u v e q (i-(left k-10)).toNat else x i

def board (k : Nat) (u v e q : Bool) := put k u v e q stock

theorem idle (k : Nat) : board k true true true true=stock := by
  funext i
  have a (j : Nat) : change true true true true j=false := by
    unfold change
    repeat' first | rfl | split
  rw [board,put,a,Bool.xor_false,ite_self]

theorem anchor (k : Nat) (i : Int) : stock (left k-10+i)=pattern 4 2 i := by
  rw [show left k-10+i=left k+(i-10) by omega,align,pattern,pattern,show 12+(i-10)=2+i by omega]

theorem set (k : Nat) (u v e q : Bool) {x : Row}
    (b : ∀i : Int,left k+16≤i → x i=stock i) :
    Ready (put k u v e q x) k u v e q := by
  constructor
  · intro i l
    rw [put,if_pos (by omega),anchor,literals u v e q ⟨i,l⟩,
      show (left k-10+↑i-(left k-10)).toNat=i by omega]
  intro i
  rw [put,if_neg (by omega),b _ (by omega),Int.add_assoc,anchor,supply,pattern,pattern,
    show (2:Int)+(↑(26:Nat)+↑i)=3+↑(25:Nat)+↑i by omega]

theorem launch (k : Nat) (u v e q : Bool) : Ready (board k u v e q) k u v e q :=
  set k u v e q (fun _ _ => rfl)

theorem triple {x : Row} {k : Nat} {u v e q : Bool} (h : Ready x k u v e q) :
    Cube.Ready x k u v e := by
  have a : ∀u v e q,∀i : Fin 16,(seed u v e q).testBit (10+i.val)=
      (Cube.seed u v e).testBit i.val := by decide +kernel
  have b := Cube.drop (n:=10) (m:=16) h (a u v e q)
  rw [show left k-10+↑(10:Nat)=left k by omega] at b
  exact b

end Four
end Rule30.Succinct.West.Wave.Cube
