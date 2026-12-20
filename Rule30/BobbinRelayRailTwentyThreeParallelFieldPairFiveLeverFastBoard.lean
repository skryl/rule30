import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverFastProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The pin at the start of each packet is an unaltered command
bit. Other initial cells may hold more copies of that command,
including complements. Every bit outside the finite board is low.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

namespace Fast

open Rule30.Two.Barrington (Pin Script)
open Rule30.Two
variable {α : Type}

theorem isolated (D : Nat) (w : Script α) (s : Tape) (i : Nat) :
    ∃p : Pin α,∃f : Bool → Bool,∀v,
      reserve D (stock D (w.map (Barrington.read v)) s) i=f (Barrington.read v p) := by
  induction w generalizing D i with
  | nil => exact ⟨.low,fun _ => reserve D s i,fun _ => rfl⟩
  | cons a w ih =>
    by_cases h : i<size D
    · exact ⟨a,fun b => reserve D (link D b blank) i,
        fun v => localStock D _ _ _ _ h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : size D≤i)
    obtain ⟨p,f,e⟩ := ih (advance D) i
    refine ⟨p,f,fun v => ?_⟩
    rw [List.map_cons,stock]
    exact (congrFun (reset D _ _) i).trans (e v)

def budget (k : Nat) := span 0 k+1062
def time (k : Nat) := cost 0 k+696
def place (k : Nat) : Int := ↑(time k)-↑(15+budget k:Nat)
def sites (k : Nat) := (slot 0 k).map (fun i => -((16+i:Nat):Int))
def program (w : List Bool) := stock 0 w (triple false blank)
def tape (w : List Bool) := Rec.concat (program w) (budget w.length) blank
def seed (w : List Bool) := Machine.Fixed.supply 0 false (tape w)
def board (w : List Bool) := RingScan.row (seed w)

theorem signed (w : Script α) (z : Int) :
    ∃p : Pin α,∃b : Bool,∀v,board (w.map (Barrington.read v)) z=(b ^^ Barrington.read v p) := by
  by_cases l : 0<z
  · exact ⟨.low,false,fun v => by rw [board,RingScan.row,if_pos l];rfl⟩
  have e (v : α → Bool) : board (w.map (Barrington.read v)) z=
      if (-z).toNat<16 then (Machine.Fixed.supply 0 false blank) (-z).toNat else
        if (-z).toNat-16<budget w.length then program (w.map (Barrington.read v)) ((-z).toNat-16)
        else false := by
    rw [board,RingScan.row,if_neg l,seed,Machine.Fixed.supply,Machine.Fixed.supply,
      Rec.concat,Rec.concat]
    split
    · rfl
    rw [Machine.Fixed.preload,tape,Rec.concat,List.length_map]
    rfl
  by_cases a : (-z).toNat<16
  · exact ⟨.low,Machine.Fixed.supply 0 false blank (-z).toNat,
      fun v => by rw [e,if_pos a,Barrington.read,Bool.xor_false]⟩
  by_cases d : (-z).toNat-16<budget w.length
  · obtain ⟨p,f,q⟩ := isolated 0 w (triple false blank) ((-z).toNat-16)
    have r (v : α → Bool) : board (w.map (Barrington.read v)) z=f (Barrington.read v p) := by
      rw [e,if_neg a,if_pos d]
      exact q v
    by_cases h : f false=f true
    · refine ⟨.low,f false,fun v => ?_⟩
      rw [r,Barrington.read,Bool.xor_false]
      cases Barrington.read v p <;> simp [h]
    refine ⟨p,f false,fun v => ?_⟩
    rw [r]
    cases Barrington.read v p
    · rw [Bool.xor_false]
    cases u : f false <;> cases t : f true <;> simp [u,t] at h ⊢
  exact ⟨.low,false,fun v => by rw [e,if_neg a,if_neg d];rfl⟩

theorem outside (w : List Bool) (p : Int) (l : p≤ -↑(16+budget w.length:Nat) ∨ 0<p) :
    board w p=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [seed,Machine.Fixed.supply,Rec.concat,if_neg (by omega : ¬(-p).toNat<16),
    Machine.Fixed.preload,tape,Rec.concat,if_neg (by omega : ¬(-p).toNat-16<budget w.length)]
  rfl

theorem installed (w : List Bool) : (sites w.length).map (board w)=w := by
  rw [sites,List.map_map]
  refine Eq.trans ?_ (placed 0 w (triple false blank))
  apply List.map_congr_left
  intro i h
  have l := inside 0 _ i h
  change board w (-((16+i:Nat):Int))=program w i
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show ((16+i:Nat):Int).toNat=16+i by omega,
    seed,Machine.Fixed.supply,Rec.concat,if_neg (by omega : ¬16+i<16),Machine.Fixed.preload,
    Nat.add_sub_cancel_left,tape,Rec.concat,if_pos (by unfold budget;omega)]

end Fast

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
