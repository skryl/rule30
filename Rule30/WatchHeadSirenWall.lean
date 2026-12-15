import Rule30.CompassQueueStationBand

/-! A stationary receiver with the 155-cell tail can never truncate
the Queue odometer. At every doubled strobe a specific site in the
unreached part of the wall disagrees with its starting bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (field push column backward periodic)

def Tail (x : Row) (b : Int) := ∀ i : Nat, x (b-i)=Watched.Control.ground 0 i

theorem rule (t i : Nat) :
    Watched.Control.ground (t+1) (i+1)=localRule (Watched.Control.ground t (i+2)) (Watched.Control.ground t (i+1)) (Watched.Control.ground t i) := by
  have a := backward t (i+1)
  have b := backward t i
  change _=localRule (field t (i+2)).1 (field t (i+1)).1 (Watched.Control.ground t i)
  rw [a]
  simp only [push,localRule,show (field t (i+1)).2=Watched.Control.ground t i from
    congrArg Prod.snd b,show (field t (i+1)).1=Watched.Control.ground t (i+1) from rfl]
  exact (show ∀ p q r : Bool,p=((p^^(q||r))^^(q||r)) by decide) _ _ _

theorem Tail.run {x : Row} {b : Int} (h : Tail x b) (t i : Nat) (a : t≤i) :
    Rule30.run x t (b-i)=Watched.Control.ground t i := by
  induction t generalizing i with
  | zero => exact h _
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [Rule30.run,Rule30.step,
        show b-↑(i+1:Nat)-1=b-↑(i+2:Nat) by omega,
        show b-↑(i+1:Nat)+1=b-↑i by omega,ih _ (by omega),ih _ (by omega),
        ih _ (by omega),rule]

theorem period (t i : Nat) : Watched.Control.ground t (i%155)=Watched.Control.ground t i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<155
    · rw [Nat.mod_eq_of_lt h]
    rw [show i%155=(i-155)%155 by omega,ih (i-155) (by omega),Watched.Control.ground,Watched.Control.ground,field,field,
      ←periodic (i-155),show i-155+155=i by omega]

def extra : Nat → Nat
  | 1 => 1
  | 2 => 5
  | 4 => 4
  | 8 | 256 | 202 => 2
  | 94 | 66 | 126 | 194 => 1
  | 188 => 3
  | _ => 0

def representative (j : Nat) := if j=0 then 0 else (j-1)%20+1

theorem residue (j : Nat) : 2^j%310=2^(representative j)%310 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,←Nat.mul_mod,Nat.mul_comm,←Nat.pow_succ']
    by_cases p : representative j=20
    · rw [p,show representative (j+1)=1 by unfold representative at *;cases j <;> simp at * <;> omega]
    rw [show representative (j+1)=representative j+1 by unfold representative at *;cases j <;> simp at * <;> omega]

set_option maxHeartbeats 1000000 in
theorem mismatch (j : Fin 21) :
    let t := (2^j.val)%310
    Watched.Control.ground t (extra t)≠Watched.Control.ground 0 (t%155+extra t) := by decide +revert +kernel

theorem odd (j : Nat) :
    let t := 2^j
    Watched.Control.ground t (extra (t%310))≠Watched.Control.ground 0 (t%155+extra (t%310)) := by
  have a := mismatch ⟨representative j,by unfold representative;split <;> omega⟩
  dsimp only at a ⊢
  rw [←residue] at a
  rw [show (2^j%310)%155=2^j%155 by omega] at a
  simp only [Watched.Control.ground,field,show (2^j%310)%10=2^j%10 by omega] at a ⊢
  exact a

def reach (b r : Int) (t : Nat) :=
  155*((t+(b-r).toNat)/155+1)+extra (t%310)

def witness (b r : Int) (t : Nat) :=
  (r-b+↑(reach b r t)+↑t).toNat

theorem witnessAt (b r : Int) (t : Nat) :
    t≤reach b r t ∧ r-↑(witness b r t)=b-↑(reach b r t)-↑t := by
  unfold witness reach
  omega

theorem Tail.changed {x : Row} {b : Int} (h : Tail x b) (r : Int) (j : Nat) :
    frame x (2^j) (r-↑(witness b r (2^j))) ≠ x (r-↑(witness b r (2^j))) := by
  have w := witnessAt b r (2^j)
  rw [w.2,frame,Int.sub_add_cancel,h.run _ _ w.1,show b-↑(reach b r (2^j))-↑(2^j:Nat)=b-↑(2^j+reach b r (2^j):Nat) by omega,h]
  have a := odd j
  dsimp only at a
  rw [←period,←period 0,show reach b r (2^j)%155=extra (2^j%310)%155 by unfold reach;omega,
    show (2^j+reach b r (2^j))%155=(2^j%155+extra (2^j%310))%155 by unfold reach;omega,
    period,period 0]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
