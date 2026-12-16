import Rule30.PentaTollEastWire

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! One ordinary orbit. No raw reading is supplied at runtime. -/

open Routing.Op (Pins)
open HiddenTile.Holly.Home (period)

abbrev Program := Nat → Card
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => load (p n) (build p (n+1) k)

def supply (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def row (p : Program) (a : State) (u : List Bool) : Row := fun j =>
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

theorem seed (p : Program) (a : State) (u : List Bool) :
    Held (row p a u) (supply p 0) a := by
  constructor
  · intro j l;rw [row,if_pos l]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

def state (p : Program) (x : Row) (a : State) : Nat → State
  | 0 => a
  | i+1 => update (p i) (state p x a i) (run x (period*i))

theorem runs {p : Program} {x : Row} {a : State} (h : Held x (supply p 0) a) (i : Nat) :
    Held (run x (period*i)) (supply p i) (state p x a i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Nat.mul_succ,run_add,state]
    exact application ⟨ih.base.trans (assembled p i),ih.data⟩

theorem listening {p : Program} {x : Row} {a : State} (h : Held x (supply p 0) a)
    {i : Nat} (l : (p i).listen=true) (c : (p i).action (state p x a i)=2) :
    let t := period*i
    run x (t+69106) 166=false ∧ run x (t+69106) 167=true ∧
    run x (t+69108) 168=(run x (t+69106) 168 && (run x (t+69106) 169 || run x (t+69106) 170)) ∧
    Held (run x (t+period)) (supply p (i+1)) (emit (p i).direct (run x (t+69108) 168)) := by
  have y := runs h i
  have u := assembled p i
  rw [load,if_pos l] at u
  have z : Carries (p i).slot (state p x a i) 2 := by
    rw [←c];exact (p i).works _
  obtain ⟨v,b,k,f⟩ := reading z ⟨y.base.trans u,y.data⟩
  dsimp only
  rw [run_add,run_add x _ 69108,run_add x _ period,k]
  exact ⟨v,b,rfl,f⟩

end Rule30.Penta.Toll.East
