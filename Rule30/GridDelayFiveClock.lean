import Rule30.GridDelayFiveSerialReturn

/-!
Nine common sites distinguish all 512 phases of the serial
calculation. Observation uses a single current row. Every sampled
site lies east of the operands, so even arbitrary western changes
leave the clock unchanged at every later tick.
-/
namespace Rule30.Grid.DelayWord.Five.Clock
open Ruler (frame)
open Transit.Front (Rays find)
open HiddenTile (Strip)
open Receiver (evolved)

def ray (k : Fin 9) : Int :=
  match k.val with
  | 0 => 2
  | 1 => 0
  | 2 => -1
  | 3 => -3
  | 4 => -4
  | 5 => -12
  | 6 => -13
  | 7 => -16
  | _ => -20

def base : Nat := 0x1f00000
def nine (x : Row) (k : Fin 9) := x (ray k)
def stamp (v : Nat) (k : Fin 9) := v.testBit (8-k.val)

theorem range (k : Fin 9) : -20≤ray k ∧ ray k≤2 :=
  (show ∀ k,-20≤ray k ∧ ray k≤2 by decide) k

theorem slab (n : Nat) : Strip seed (-21) n base := by
  intro j _
  by_cases h : j<25
  · have z : ∀ i : Fin 25,seed (-21+↑i.val)=base.testBit i.val := by decide
    exact z ⟨j,h⟩
  rw [start.2 _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show base<2^25 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem row (t : Nat) : Strip (frame seed t) (-21) 25 (evolved t base) := by
  have g := Receiver.cone (slab (25+2*t)) t
  rwa [Nat.add_sub_cancel] at g

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem specific (k : Fin 9) : Rightmost (frame seed (1*2^k.val)) seed (ray k) := by
  have p : ∀ (j : Fin 9) (a : Fin 25),
      let v := (evolved (1*2^j.val) base).testBit a.val
      let w := base.testBit a.val
      (-21+↑a.val=ray j → v≠w) ∧ (ray j< -21+↑a.val → v=w) := by decide +kernel
  have b := range k
  constructor
  · let n := (ray k+21).toNat
    have h := (p k ⟨n,by unfold n;omega⟩).1 (by unfold n;dsimp;omega)
    rw [←row _ n (by unfold n;omega),←slab 25 n (by unfold n;omega),
      show (-21:Int)+↑n=ray k by unfold n;omega] at h
    exact h
  intro i l
  by_cases h : 3<i
  · exact (Pulse.front start.2 _ _ h).trans (start.2 _ h).symm
  let n := (i+21).toNat
  have e := (p k ⟨n,by unfold n;omega⟩).2 (by unfold n;dsimp;omega)
  rw [←row _ n (by unfold n;omega),←slab 25 n (by unfold n;omega),
    show (-21:Int)+↑n=i by unfold n;omega] at e
  exact e

theorem same (t u : Nat) :
    nine (frame seed t)=nine (frame seed u) ↔ t%512=u%512 := by
  obtain ⟨r,h,_⟩ := Transit.Front.finite edge start.2 1 (by decide)
  have a (k : Fin 9) := (h k.val).unique (specific k)
  have read (v : Nat) (k : Fin 9) :
      Transit.Front.sample seed 1 r 0 0 (v%512) k.val=nine (frame seed v) k := by
    have g := h.right 9 (v%512) (v/512) (h.earlier (i:=k.val) k.isLt)
    rw [show v%512+1*2^9*(v/512)=v by omega] at g
    rw [Transit.Front.sample,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.zero_add,Nat.zero_add,
      ←g,nine,a]
  constructor
  · intro l
    let w : Nat → Bool := fun i => frame seed u (r i)
    have f (v : Nat) (z : nine (frame seed v)=nine (frame seed u)) :
        find seed 1 r 0 0 w 9=v%512 := by
      apply h.unique (by omega)
      intro i b
      rw [read v ⟨i,b⟩,z,nine,←a]
    exact (f t l).symm.trans (f u rfl)
  intro z
  funext k
  rw [←read,←read,z]

def date (a : Fin 6) : Nat :=
  match a.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 35
  | 4 => 236
  | _ => 348

def code (a : Fin 6) : Nat :=
  match a.val with
  | 0 => 0b111000000
  | 1 => 0b100010000
  | 2 => 0b011100000
  | 3 => 0b011101111
  | 4 => 0b110101000
  | _ => 0b110111100

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem snapshot (t : Nat) (a : Fin 6) :
    nine (frame seed t)=stamp (code a) ↔ t%512=date a := by
  have p : ∀ (b : Fin 6) (k : Fin 9),
      (evolved (date b) base).testBit (ray k+21).toNat=stamp (code b) k := by decide +kernel
  have h : nine (frame seed (date a))=stamp (code a) := by
    funext k
    have b := range k
    have e := (row (date a) (ray k+21).toNat (by omega)).trans (p a k)
    rwa [show (-21:Int)+↑(ray k+21).toNat=ray k by omega] at e
  rw [←h,same,Nat.mod_eq_of_lt ((show ∀ b,date b<512 by decide) a)]

theorem independent {x y : Row} (h : ∀ i≥ -20,x i=y i) (t : Nat) :
    nine (frame x t)=nine (frame y t) :=
  funext fun k => Ruler.same h t _ (range k).1

end Rule30.Grid.DelayWord.Five.Clock
