import Rule30.WatchHeadWalkGate

/-!
A physical read of a written record. The newly occupied Y cell and
the held X cell become the two inputs to a NOR at the next slot.
That output selects the next bank. A further raw cell responds to
the output, even in a diagnostic copy with only that output changed.
-/
namespace Rule30.HeadWalk
open Packet (Has agree evolve)
open Plan.Packed (join)
open Quad.Glider (after)
open Ruler (frame)

def room : Nat := 0x741d0741d0741d0741d0741d0741d0741d0741d0741d01b9

def setPair (x : Row) (l r : Bool) : Row := fun j =>
  if j= -5 then l else if j= -6 then r else x j

def force (x : Row) (j : Int) (e : Bool) := if e then edit x j else x

theorem ample (t : Nat) : Has (train.phase t) 0 192 room := by
  have z : ∀ j : Fin 192,room.testBit j.val=base (0+↑j.val) := by decide +kernel
  intro i hi
  rw [train.reset _ _ (by change 0≤(0:Int)+↑i;omega)]
  exact z ⟨i,hi⟩

theorem intervene {x : Row} {j : Int} {n a : Nat} (w : Has x j n a) (i : Nat) (b : Bool) :
    Has (force x (j+i) b) j n (a ^^^ (b.toNat*2^i)) := by
  intro k hk
  rw [Nat.testBit_xor,w _ hk,force]
  cases b
  · simp
  by_cases e : k=i
  · subst k;simp [edit,Nat.testBit_two_pow]
  simp [edit,Nat.testBit_two_pow,e,Ne.symm e,show (k:Int)≠↑i by omega]

def data (l r : Bool) := 100+16*l.toNat+8*r.toNat

private theorem localBits (h : Nat) (l r : Bool) :
    Has (setPair (source (32*h+1)) l r) (-9) 9 (data l r) := by
  have z : ∀ a b : Bool,∀ i : Fin 9,(data a b).testBit i.val=
      if i.val=4 then a else if i.val=3 then b else (panel 2).testBit i.val :=
    by decide +kernel
  have w := panel_all (32*h+1+1)
  rw [show panel (32*h+1+1)=panel 2 by unfold panel;rw [show (32*h+1+1)%32=2 by omega]] at w
  intro i hi
  rw [z _ _ ⟨i,hi⟩,setPair,source,w _ hi]
  dsimp only
  simp only [show -9+(i:Int)= -5 ↔ i=4 by omega,show -9+(i:Int)= -6 ↔ i=3 by omega]

private theorem word (h : Nat) (l r : Bool) :
    Has (setPair (source (32*h+1)) l r) (-9) (9+192) (join 1 9 (data l r) room) := by
  apply (localBits h l r).append
  intro i hi
  rw [setPair,if_neg (by omega),if_neg (by omega)]
  exact ample _ i hi

def readout (l r : Bool) := evolve (join 1 9 (data l r) room) 48

theorem nor (h : Nat) (l r e : Bool) :
    let x := setPair (source (32*h+1)) l r
    let y := frame x 48
    bank y 1 false=(!(l || r)) ∧
    frame (force y (-8) e) 24 (-9)=(y (-9) ^^ (l == r) ^^ e) := by
  have g : ∀ a b v : Bool,
      (readout a b).testBit 1=(!(a || b)) ∧
      (evolve (readout a b ^^^ (v.toNat*2^1)) 24).testBit 0=
        ((readout a b).testBit 0 ^^ (a == b) ^^ v) := by decide +kernel
  have w : Has (frame (setPair (source (32*h+1)) l r) 48) (-9) 57 (readout l r) :=
    after (word h l r) 48 (by decide)
  have z := after (intervene w 1 e) 24 (m:=9) (by decide)
  dsimp only
  rw [(direct _).2]
  refine ⟨(w 1 (by decide)).symm.trans (g l r e).1,?_⟩
  have v := (z 0 (by decide)).symm.trans (g l r e).2
  rw [w 0 (by decide)] at v
  exact v

private theorem pairLaw (x : Row) (l : x (-5)=false) (r : x (-6)=true) :
    setPair x false true=x ∧ setPair x false false=edit x (-6) := by
  constructor
  · funext i;unfold setPair
    split
    · subst i;exact l.symm
    split
    · subst i;exact r.symm
    rfl
  funext i;unfold setPair edit
  by_cases b : i= -5
  · rw [b,l];decide
  rw [if_neg b];split
  · subst i;rw [r];rfl
  rfl

theorem occupied (m : Layout) (z : m 0=true) (n : Nat) (a : n%8=1) :
    record m n 0 false=false ∧ record m n 0 true=true := by
  simp only [record,bit_zero,cell,z,path,a,owner]
  decide

theorem regular (n : Nat) (a : n%8=1) :
    source n (-5)=false ∧ source n (-6)=true :=
  ⟨(register n).2.1.trans (occupied mode modes.1 n a).1,
   (register n).2.2.trans (occupied mode modes.1 n a).2⟩

theorem replace (n : Nat) (a : n%8=1) :
    setPair (source n) false true=source n ∧
    setPair (source n) false false=edit (source n) (-6) :=
  pairLaw (source n) (regular n a).1 (regular n a).2

end Rule30.HeadWalk
