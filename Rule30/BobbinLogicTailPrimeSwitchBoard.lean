import Rule30.BobbinLogicTailPrimeSwitchPhase
import Rule30.ComplexityTap

/-!
A literal two-site encoding for each command. Every command costs
9,432 ticks on every register state. The 36-site header introduces
one clock period before marker 2, with its first two ticks folded
into the initial row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

def header : Tape := (0xf40d00000:Nat).testBit
def prepare (v : List Bool) := Rec.concat header 36
  (tape (layout v) (Repeat.unscan two zero))
def seed (v : List Bool) := Rec.concat (steps header 2) 36 (load (layout v) zero)
def board (v : List Bool) := RingScan.row (seed v)

theorem start (v : List Bool) :
    Future (prepare v) 36 (history.reverse++pattern 2) := by
  have h : Future header 36 (history.reverse++pattern 2) := by
    unfold Future
    decide +kernel
  refine Race.Guard.agree (by decide) h ?_
  intro i l
  rw [prepare,Rec.concat,if_pos l]

theorem ready (v : List Bool) :
    Mark (steps (prepare v) 12) 36 (pattern 2) ∧
    drop (steps (prepare v) 12) 36=tape (layout v)
      (fillTrace history (Repeat.unscan two zero)) := by
  obtain ⟨h,m⟩ := Live.split (start v)
  have t : trace (steps (prepare v) 12) 36 12=history := h
  refine ⟨⟨m⟩,?_⟩
  rw [Repeat.before,t,prepare,Rec.tail]
  have e : ∀w s, fillTrace history (tape w s)=tape w (fillTrace history s) := by
    intro w s
    induction w with
    | nil => rfl
    | cons a w ih =>
      have g := Repeat.packed history (place a (fillTrace history (tape w s)))
      rw [Prime.passive,Repeat.unpacked,ih] at g
      exact g
  exact e _ _

theorem warm (v : List Bool) : seed v=steps (prepare v) 2 := by
  have h : Future (prepare v) 36 two.reverse := by
    have e : history.reverse++pattern 2=two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start v
    rw [e] at f
    have g := (Live.split f).1
    exact g
  have t : trace (steps (prepare v) 2) 36 2=two := h
  have d : drop (steps (prepare v) 2) 36=load (layout v) zero := by
    rw [Repeat.before,t,prepare,Rec.tail,shifted,Repeat.packed]
  funext i
  by_cases l : i<36
  · rw [seed,Rec.concat,if_pos l]
    exact Machine.Fixed.tickSame (n:=36) (by intro j hj;rw [prepare,Rec.concat,if_pos hj]) _ _ l
  have e := congrFun d (i-36)
  rw [drop,show 36+(i-36)=i by omega] at e
  rw [seed,Rec.concat,if_neg l,e]

def ticks (v : List Bool) := 12+9432*v.length
def point (v : List Bool) : Int := ↑(ticks v)-↑(35+13472*v.length:Nat)

theorem physical (v : List Bool) :
    Rule30.run (board v) (ticks v) (point v) = decide (result v 2=2) := by
  obtain ⟨p,d⟩ := ready v
  have h := ((many v 2).issue (by decide) p d).2
  rw [show 36+13472*v.length=35+13472*v.length+1 by omega] at h
  have e := Rule30.Complexity.Actions.tap h
  rw [←steps_add,←steps_add,show 12+(12*(786*v.length)+2)=2+ticks v by unfold ticks;omega,
    steps_add,←warm,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,board,point] using e

theorem outside (v : List Bool) (z : Int) (h : z≤ -↑(36+13472*v.length:Nat) ∨ 0<z) :
    board v z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [seed,Rec.concat,if_neg (by omega),load_late (layout v) _ _ (by rw [span_layout];omega)]
  rfl

theorem segment (u v : List Bool) (b : Bool) (i : Nat) (l : i<13472) :
    board (u++b::v) (-↑(36+13472*u.length+i:Nat)) =
      if i=4801 then b else if i=12201 then !b else load (block false) zero i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(36+13472*u.length+i:Nat):Int).toNat=36+13472*u.length+i by omega,
    seed,Rec.concat,if_neg (by omega),
    show 36+13472*u.length+i-36=13472*u.length+i by omega,
    layout,List.flatMap_append,List.flatMap_cons,←layout,←layout,load_append,
    load_late (layout u) _ _ (by rw [span_layout];omega),
    span_layout,show 13472*u.length+i-13472*u.length=i by omega,load_append]
  exact pair _ _ _ l

theorem ports (u v : List Bool) (b : Bool) :
    board (u++b::v) (-↑(36+13472*u.length+4801:Nat)) = b ∧
    board (u++b::v) (-↑(36+13472*u.length+12201:Nat)) = !b :=
  ⟨segment u v b 4801 (by decide),segment u v b 12201 (by decide)⟩

theorem header_fixed (v : List Bool) (z : Int) (l : -36<z) :
    board v z=board [] z := by
  rw [board,board,RingScan.row,RingScan.row]
  split
  · rfl
  rw [seed,seed,Rec.concat,Rec.concat,if_pos (by omega),if_pos (by omega)]

theorem only_ports (u v : List Bool) (b : Bool) (z : Int) :
    board (u++b::v) z=
      if z = -↑(36+13472*u.length+4801:Nat) then b else
      if z = -↑(36+13472*u.length+12201:Nat) then !b else board (u++false::v) z := by
  by_cases h : -36<z
  · rw [header_fixed _ _ h,if_neg (by omega),if_neg (by omega),header_fixed (u++false::v) z h]
  by_cases l : -↑(36+13472*u.length:Nat)<z
  · rw [if_neg (by omega),if_neg (by omega),board,board,RingScan.row,RingScan.row,
      if_neg (by omega),if_neg (by omega),seed,seed,Rec.concat,Rec.concat,
      if_neg (by omega),if_neg (by omega)]
    simp only [layout,List.flatMap_append,load_append]
    apply load_early
    rw [←layout,span_layout]
    omega
  by_cases a : -↑(36+13472*u.length+13472:Nat)<z
  · obtain ⟨i,lt,rfl⟩ : ∃i : Nat,i<13472 ∧ z= -↑(36+13472*u.length+i:Nat) :=
      ⟨(-z).toNat-(36+13472*u.length),by omega,by omega⟩
    rw [segment u v b i lt,segment u v false i lt]
    by_cases e : i=4801
    · subst i;rw [if_pos rfl,if_pos rfl]
    by_cases f : i=12201
    · subst i;rw [if_neg (by omega),if_pos rfl,if_neg (by omega),if_pos rfl]
    rw [if_neg e,if_neg f,if_neg (by omega),if_neg (by omega),if_neg e,if_neg f]
  rw [if_neg (by omega),if_neg (by omega),board,board,RingScan.row,RingScan.row,
    if_neg (by omega),if_neg (by omega),seed,seed,Rec.concat,Rec.concat,
    if_neg (by omega),if_neg (by omega)]
  simp only [layout,List.flatMap_append,List.flatMap_cons,load_append]
  rw [load_late (u.flatMap block) _ _ (by rw [←layout,span_layout];omega),
    load_late (u.flatMap block) _ _ (by rw [←layout,span_layout];omega),
    load_late (block b) _ _ (by rw [span_block,←layout,span_layout];omega),
    load_late (block false) _ _ (by rw [span_block,←layout,span_layout];omega),
    span_block,span_block]

end Field.Pair.Prime.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
