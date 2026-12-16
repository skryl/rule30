import Rule30.MovingReelHornCompiler
import Rule30.DoubleRelayBobbinTrackNineSupply

/-!
The timing part of a Nine word can be supplied in its original
order. Each input bit controls its own eight-symbol block and the
time spent on that block.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (wall)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open Sieve (field slot push ticks site cell image)
open Horn (Open Live span)
open DoubleRelay.Bobbin.Track.Timing (ones)

def block (b : Bool) : Word := [false,b,false,false,false,false,false,false]
def tape (e : Word) := e.flatMap block
def cost (e : Word) := e.length+ones e
def atPin (z : Row) (n t : Nat) := run z (88*n+t) (-17)
def letters (z : Row) (n : Nat) := run z (88*n+16) (-17)

variable {z y : Row} {n t : Nat} {i : Fin 4} {b : Bool} {e w : Word}

theorem mult (e : Word) : (tape e).length=8*e.length := by
  induction e with
  | nil => rfl
  | cons b e ih =>
    rw [tape,List.flatMap_cons,List.length_append,←tape,ih,List.length_cons,Nat.mul_succ,
      Nat.add_comm];rfl

theorem cons (b : Bool) (e : Word) : cost (b::e)=(1+b.toNat)+cost e := by
  cases b <;> simp [cost,ones] <;> omega

theorem extend (e w : Word) : cost (e++w)=cost e+cost w := by
  simp [cost,ones];omega

theorem spanBlock (b : Bool) (w : Word) :
    span (block b++w)=88*(1+b.toNat)+span w := by
  rw [span,span,image,image,List.flatMap_append,List.length_append,Nat.mul_add]
  cases b <;> rfl

theorem time (e : Word) : span (tape e)=88*cost e := by
  induction e with
  | nil => rfl
  | cons b e ih =>
    rw [tape,List.flatMap_cons,←tape,spanBlock,ih,cons];omega

theorem after (f : Live z (field y n w)) (a : Open y) : Live (run z (span w)) y := by
  by_cases h : true∈w
  · exact .inr (f.mark a h)
  rcases f with g|g
  · rw [g];exact .inl (Horn.plain a h)
  exact .inr (g.advance a.1).1

theorem append (y : Row) (n : Nat) (u v : Word) :
    field y n (u++v)=field (field y (n+u.length) v) n u := by
  induction u generalizing n with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append,field,field,ih,List.length_cons,show n+1+u.length=n+(u.length+1) by omega]

theorem cut (f : Live z (field y n (block b++w))) (a : Open y) :
    Live (run z (88*(1+b.toNat))) (field y (n+8) w) := by
  rw [append] at f
  have d := after f (a.field _ _)
  rw [show span (block b)=88*(1+b.toNat) by cases b <;> rfl] at d
  exact d

private theorem pins (i : Fin 4) (t : Fin 3) :
    cell none wall 22 t.val=false ∧ cell (some i) wall 22 (77+t.val)=false := by
  decide +revert +kernel

theorem gap (f : Live z (push none y)) (a : Open y) (l : t<3) : run z t (-17)=false := by
  have h : t<ticks none := by change t<11;omega
  rw [←show site 22=(-17) by decide,f.cell (Nat.le_of_lt h),a.1.cell _ (by decide) h]
  exact (pins 0 ⟨t,l⟩).1

theorem middle (f : Live z (push (some i) y)) (a : Open y) (l : t<3) :
    run z (77+t) (-17)=false := by
  have h : 77+t<ticks (some i) := by change 77+t<99;omega
  rw [←show site 22=(-17) by decide,f.cell (Nat.le_of_lt h),a.1.cell _ (by decide) h]
  exact (pins i ⟨t,l⟩).2

theorem read (f : Live z (push (slot n b) y)) (a : Open y) : run z 5 (-17)=b := by
  have h : 5<ticks (slot n b) := by cases b <;> simp [slot,ticks]
  rw [←show site 22=(-17) by decide,f.cell (Nat.le_of_lt h),a.1.cell _ (by decide) h]
  have d (s : Sieve.Slot) : cell s wall 22 5=s.isSome := by cases s <;> decide +revert +kernel
  rw [d];cases b <;> rfl

end Rule30.MovingReel.Nine
