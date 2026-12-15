import Rule30.CompassSirenGrow
import Rule30.CompassQueueMarked

/-!
Read any Queue digit from one row. Once a prefix is known,
the indicated tap is compared with its calibration for that
prefix alone. A second tap distinguishes zero from the end.
No clock measurement or knowledge of the suffix is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Queue (Panel launch limit body)

variable (q : Panel)

def changed (x : Row) (j : Nat) (u : Word) (d : Nat) :=
  let r := q.tap (limit j u+d)
  x r ^^ q.deck j u r

def probe (x : Row) (j : Nat) (u : Word) : Option Bool :=
  if changed q x j u 1 then some true
  else if changed q x j u 2 then some false else none

theorem addition (j : Nat) (u v : Word) (d c : Nat) (h : body v=2^d*c) :
    launch j (u++v)=launch j u+2^(limit j u+d)*c := by
  rw [Queue.added,h,Nat.pow_add,Nat.mul_assoc,Nat.add_comm]

theorem turned (j : Nat) (u v : Word) (d c : Nat) (h : body v=2^d*c) :
    changed q (q.deck j (u++v)) j u d=decide (c%2=1) := by
  rw [changed]
  dsimp only [Queue.Panel.deck]
  rw [addition _ _ _ _ _ h,q.stride]
  cases q.stream (launch j u) (q.tap (limit j u+d)) <;> simp

theorem firstBit (j : Nat) (u : Word) (b : Bool) (v : Word) :
    changed q (q.deck j (u++b::v)) j u 1=b := by
  rw [turned q j u (b::v) 1 (body (b::v)/2) (Queue.twice _).symm]
  cases b <;> simp [body,Bool.toNat] <;> omega

theorem secondBit (j : Nat) (u v : Word) :
    changed q (q.deck j (u++false::v)) j u 2=true := by
  rw [turned q j u _ 2 (1+2*body v) (by simp [body,Bool.toNat];omega)]
  exact decide_eq_true (by omega)

theorem read (j : Nat) (u v : Word) :
    probe q (q.deck j (u++v)) j u=v.head? := by
  cases v with
  | nil => simp [probe,changed]
  | cons b v =>
    rw [probe,firstBit]
    cases b
    · rw [secondBit];rfl
    rfl

theorem preservedBand (j : Nat) (u v : Word) (d c : Nat) (h : body v=2^d*c)
    (i : Int) (a : q.tap (limit j u+d)<i) :
    q.deck j (u++v) i=q.deck j u i := by
  rw [Queue.Panel.deck,Queue.Panel.deck,addition j u v d c h,q.periodic _ _ _ _ a]

theorem flagTap (j : Nat) (u : Word) :
    let r := q.tap (limit j u+2)
    let x := q.deck j u
    let y := q.deck j (u++flag)
    y r=(!x r) ∧ (∀ i>r, y i=x i) ∧
      changed q y j (u++[false]) 1=true ∧
      changed q y j (u++[false,true]) 1=true := by
  have k : body flag=2^2*621 := rfl
  refine ⟨?_,preservedBand q _ _ _ _ _ k,?_,?_⟩
  · dsimp only [Queue.Panel.deck]
    rw [addition _ _ _ _ _ k,q.stride,decide_eq_true (by decide),Bool.xor_true]
  · have g := firstBit q j (u++[false]) true [true,false]
    rw [List.append_assoc] at g
    exact g
  have g := firstBit q j (u++[false,true]) true [false]
  rw [List.append_assoc] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Siren
