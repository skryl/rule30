import Rule30.PentaTollEastQuartetWire

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 650

/-! One ordinary orbit. No raw reading is supplied at runtime. -/

open Routing.Op (Pins)
open HiddenTile.Holly.Home (period)

abbrev Program := Nat → Card
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => load (p n) (build p (n+1) k)

def supply (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def row (p : Program) (a : Register) (u : List Bool) : Row := fun j =>
  if j<0 then supply p 0 j else if j<8 then (packet a).testBit j.toNat
  else u[(j-8).toNat]?.getD false

theorem stable (p : Program) (n u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build p n u) (69537*k) (build p n v) := by
  induction k generalizing n u v with
  | zero => intro i g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [build,build,show 69537*(k+1)=69537+69537*k by omega]
        exact same (p n) (ih (n+1) u v (by omega) (by omega))

theorem pins (p : Program) (n k : Nat) :
    Pins (supply p n) (69537*k) (build p n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable p n ((-j).toNat/69537+1) k (min ((-j).toNat/69537+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem assembled (p : Program) (n : Nat) :
    LeftEq (supply p n) (load (p n) (supply p (n+1))) := by
  intro j u
  let k := (-j).toNat/69537
  rw [supply,if_pos u,build]
  exact (same (p n) (pins p (n+1) k) j (by unfold k;omega) u).symm

theorem seed (p : Program) (a : Register) (u : List Bool) :
    Held (row p a u) (supply p 0) a := by
  constructor
  · intro j l;rw [row,if_pos l]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

def state (p : Program) (x : Row) (a : Register) : Nat → Register
  | 0 => a
  | i+1 => update (p i) (state p x a i) (run x (period*i))

theorem runs {p : Program} {x : Row} {a : Register} (h : Held x (supply p 0) a) (i : Nat) :
    Held (run x (period*i)) (supply p i) (state p x a i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Nat.mul_succ,run_add,state]
    exact application ⟨ih.base.trans (assembled p i),ih.data⟩

theorem listening {p : Program} {x : Row} {a : Register} (h : Held x (supply p 0) a)
    {i : Nat} (l : p i=none) :
    let t := period*i
    let d := decode (run x (t+69108) 168) (run x (t+69108) 169) (run x (t+69108) 170)
    run x (t+69106) 166=false ∧ run x (t+69106) 167=true ∧
    run x (t+period) 5=(destination d).val.testBit 0 ∧
    run x (t+period) 4=(destination d).val.testBit 1 := by
  have y := runs h i
  have u := assembled p i
  rw [l,load] at u
  have v := reading (erased (state p x a i)) ⟨y.base.trans u,y.data⟩
  dsimp only
  rw [run_add,run_add x _ 69108,run_add x _ period]
  exact v

end Rule30.Penta.Toll.East.Quartet
