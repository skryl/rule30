import Rule30.BobbinLogicTailPrimeWeightProgram

/-! Finite ordinary rows with register instructions, guarded arithmetic and nondestructive reads. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Weight
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Switch (load_append load_early load_late zero)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

open Finger (header)
def prepare (v : List Op) := Rec.concat header 36
  (tape (layout v) (Repeat.unscan Switch.two zero))
def seed (v : List Op) := Rec.concat (steps header 2) 36 (Switch.load (layout v) zero)
def board (v : List Op) := RingScan.row (seed v)

theorem start (v : List Op) :
    Future (prepare v) 36 (history.reverse++pattern 2) := by
  apply Race.Guard.agree (by decide) (Finger.start [])
  intro i l
  rw [prepare,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem ready (v : List Op) :
    Mark (steps (prepare v) 12) 36 (pattern 2) ∧
    drop (steps (prepare v) 12) 36=tape (layout v)
      (fillTrace history (Repeat.unscan Switch.two zero)) := by
  obtain ⟨h,m⟩ := Live.split (start v)
  have t : trace (steps (prepare v) 12) 36 12=history := h
  refine ⟨⟨m⟩,?_⟩
  rw [Repeat.before,t,prepare,Rec.tail]
  exact waiting (layout v) _ 1

theorem warm (v : List Op) : seed v=steps (prepare v) 2 := by
  have h : Future (prepare v) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start v
    rw [e] at f
    have g := (Live.split f).1
    exact g
  have t : trace (steps (prepare v) 2) 36 2=Switch.two := h
  have d : drop (steps (prepare v) 2) 36=Switch.load (layout v) zero := by
    rw [Repeat.before,t,prepare,Rec.tail,Switch.shifted,Repeat.packed]
  funext i
  by_cases l : i<36
  · rw [seed,Rec.concat,if_pos l]
    exact Machine.Fixed.tickSame (n:=36) (by intro j hj;rw [prepare,Rec.concat,if_pos hj]) _ _ l
  have e := congrFun d (i-36)
  rw [drop,show 36+(i-36)=i by omega] at e
  rw [seed,Rec.concat,if_neg l,e]

def ticks (v : List Op) := 202+12*cost v
def point (v : List Op) : Int := ↑(ticks v)-↑(36+width v+265:Nat)

theorem physical (v w : List Op) (q : Safe v 2 0) :
    Rule30.run (board (v++Op.read::w)) (ticks v) (point v) =
      decide (0<amount v 2 0) := by
  obtain ⟨h,d⟩ := ready (v++Op.read::w)
  have r : State (steps (prepare (v++Op.read::w)) 12) 36 0 2 := ⟨rfl,h⟩
  have e := sample v w (by decide) r d q
  rw [←steps_add,show 12+(12*cost v+192)=2+ticks v by unfold ticks;omega,
    steps_add,←warm,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,board,point] using e

theorem outside (v : List Op) (z : Int) (h : z≤ -↑(36+width v:Nat) ∨ 0<z) :
    board v z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [seed,Rec.concat,if_neg (by omega),load_late (layout v) _ _ (by rw [span_layout];omega)]
  rfl

theorem segment (u v : List Op) (b : Bool) (i : Nat) (l : i<9586) :
    board (u++Op.pin b::v) (-↑(36+width u+i:Nat)) =
      if i=6555 then b else Switch.load (Finger.block false) zero i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(36+width u+i:Nat):Int).toNat=36+width u+i by omega,
    seed,Rec.concat,if_neg (by omega),
    show 36+width u+i-36=width u+i by omega,
    layout,List.flatMap_append,List.flatMap_cons,←layout,←layout,load_append,
    load_late (layout u) _ _ (by rw [span_layout];omega),
    span_layout,show width u+i-width u=i by omega,load_append]
  exact Finger.pair b _ _ l

theorem port (u v : List Op) (b : Bool) :
    board (u++Op.pin b::v) (-↑(36+width u+6555:Nat)) = b :=
  segment u v b 6555 (by decide)

theorem header_fixed (v : List Op) (z : Int) (l : -36<z) :
    board v z=board [] z := by
  rw [board,board,RingScan.row,RingScan.row]
  split
  · rfl
  rw [seed,seed,Rec.concat,Rec.concat,if_pos (by omega),if_pos (by omega)]

theorem only_port (u v : List Op) (b : Bool) (z : Int) :
    board (u++Op.pin b::v) z=
      if z = -↑(36+width u+6555:Nat) then b else board (u++Op.pin false::v) z := by
  by_cases h : -36<z
  · rw [header_fixed _ _ h,if_neg (by omega),header_fixed (u++Op.pin false::v) z h]
  by_cases l : -↑(36+width u:Nat)<z
  · rw [if_neg (by omega),board,board,RingScan.row,RingScan.row,
      if_neg (by omega),if_neg (by omega),seed,seed,Rec.concat,Rec.concat,
      if_neg (by omega),if_neg (by omega)]
    simp only [layout,List.flatMap_append,load_append]
    apply load_early
    rw [←layout,span_layout]
    omega
  by_cases a : -↑(36+width u+9586:Nat)<z
  · obtain ⟨i,lt,rfl⟩ : ∃i : Nat,i<9586 ∧ z= -↑(36+width u+i:Nat) :=
      ⟨(-z).toNat-(36+width u),by omega,by omega⟩
    rw [segment u v b i lt,segment u v false i lt]
    by_cases e : i=6555
    · subst i;rw [if_pos rfl,if_pos rfl]
    rw [if_neg e,if_neg (by omega),if_neg e]
  rw [if_neg (by omega),board,board,RingScan.row,RingScan.row,
    if_neg (by omega),if_neg (by omega),seed,seed,Rec.concat,Rec.concat,
    if_neg (by omega),if_neg (by omega)]
  simp only [layout,List.flatMap_append,List.flatMap_cons,load_append]
  have hpin (b : Bool) : (Op.pin b).tiles=Finger.block b := rfl
  rw [hpin,hpin,load_late (u.flatMap Op.tiles) _ _ (by rw [←layout,span_layout];omega),
    load_late (u.flatMap Op.tiles) _ _ (by rw [←layout,span_layout];omega),
    load_late (Finger.block b) _ _ (by rw [Finger.span_block,←layout,span_layout];omega),
    load_late (Finger.block false) _ _ (by rw [Finger.span_block,←layout,span_layout];omega),
    Finger.span_block,Finger.span_block]

end Field.Pair.Prime.Weight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
