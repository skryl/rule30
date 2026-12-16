import Rule30.MovingReelRecastEdit

/-!
One ordinary cold pulse produces a nonconstant thirteen-bit pattern.
Read site −127 every eleven ticks, starting at tick zero.
-/
namespace Rule30.MovingReel.Bloom
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open HiddenTile.Ivy.Fifo (Word)
open Gauge (wire base)

def program : Word :=
  [true,false,true,true,false,false,true,true,true,false,false,false,false]

def lower := 0x7fff69ed3da7b4f69ed3da7b4f69ed3da7b4
def upper := 0x2d65acb596b2d65acb596b2d65acb596b2d6
def result := 0x55aabd1b90767325be3e54688447abc81251

variable {t n : Nat} {j : Int}

theorem early (h : t<132) :
    run (wire true) t 5=lower.testBit t ∧ run (wire true) t 6=upper.testBit t := by
  rw [wire,if_pos rfl,Cancel.Feedback.Cascade.reference,←run_add,
    Cancel.Feedback.behind 0 2 (by change (-441:Int)+(314+t:Nat)<5;omega),
    Cancel.Feedback.behind 0 2 (by change (-441:Int)+(314+t:Nat)<6;omega),periodic,periodic]
  exact (by decide +kernel : ∀i : Fin 132,bit (12+39*↑(314+i.val:Nat)+5)=lower.testBit i.val ∧
    bit (12+39*↑(314+i.val:Nat)+6)=upper.testBit i.val) ⟨t,h⟩

theorem late (g : 132≤t) (h : t<143) : run (wire true) t 5=true ∧ lower.testBit t=true := by
  rw [wire,if_pos rfl,Cancel.Feedback.Cascade.reference,←run_add,
    show 314+t=Cancel.Feedback.visit 0 2+(t-132) by change 314+t=446+(t-132);omega,
    (Cancel.Feedback.ends _ _ (by omega)).1,Gauge.lowSignal]
  have q := (by decide +kernel : ∀i : Fin 11,Cancel.Feedback.drive false i.val=true ∧
    lower.testBit (132+i.val)=true) ⟨t-132,by omega⟩
  dsimp only at q
  rwa [Nat.add_sub_of_le g] at q

def here (n : Nat) : Int := 5-↑n
def prev (j : Int) (a b : Nat) :=
  (a ||| b) ^^^ (((a >>> 1) % 2^142) ||| (if bit (246+j) then 2^142 else 0))
def pair : Nat → Nat × Nat
  | 0 => (lower,upper)
  | n+1 =>
    let p := pair n
    (prev (here n) p.1 p.2,p.1)

structure Fits (j : Int) (a b : Nat) : Prop where
  left : ∀t<143,run (wire true) t j=a.testBit t
  right : ∀t<143,a.testBit t=true ∨ run (wire true) t (j+1)=b.testBit t

theorem start : Fits 5 lower upper := by
  constructor
  · intro t l
    by_cases h : t<132
    · exact (early h).1
    exact (late (by omega) l).1.trans (late (by omega) l).2.symm
  intro t l
  by_cases h : t<132
  · exact .inr (early h).2
  exact .inl (late (by omega) l).2

theorem finalCell (l : j<6) : run (wire true) 143 j=bit (246+j) := by
  rw [Gauge.returns _ _ l,base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem cap (t : Nat) :
    (if bit (246+j) then 2^142 else 0 : Nat).testBit t=(bit (246+j) && decide (142=t)) := by
  cases bit (246+j)
  · simp
  exact Nat.testBit_two_pow

theorem Fits.extend {a b : Nat} (g : Fits j a b) (l : j<6) :
    Fits (j-1) (prev j a b) a := by
  constructor
  · intro t h
    have q : ((a >>> 1) % 2^142 ||| (if bit (246+j) then 2^142 else 0)).testBit t=
        run (wire true) (t+1) j := by
      rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,cap]
      by_cases m : t<142
      · rw [decide_eq_true m,decide_eq_false (by omega : ¬142=t),g.left _ (by omega),Nat.add_comm 1]
        simp
      rw [show t=142 by omega,finalCell l]
      simp
    have e : (a ||| b).testBit t=
        (run (wire true) t j || run (wire true) t (j+1)) := by
      rw [Nat.testBit_or,g.left _ h]
      rcases g.right t h with f|f
      · rw [f,Bool.true_or,Bool.true_or]
      rw [f]
    rw [prev,Nat.testBit_xor,q,e,run,step,localRule]
    exact (by decide : ∀x y z : Bool,x=((y||z) ^^ (x ^^ (y||z)))) _ _ _
  intro t h
  exact .inr (by rw [Int.sub_add_cancel,g.left _ h])

theorem pairFits (n : Nat) : Fits (here n) (pair n).1 (pair n).2 := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [pair,show here (n+1)=here n-1 by unfold here;omega]
    exact ih.extend (by unfold here;omega)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem stored : (pair 132).1=result := by decide +kernel

theorem generated (i : Nat) (l : i<13) :
    program[i]?=some (run (wire true) (11*i) (-127)) := by
  have q := (pairFits 132).left (11*i) (by omega)
  rw [show here 132=(-127) by decide,stored] at q
  rw [q]
  exact (by decide +kernel : ∀j : Fin 13,program[j.val]?=some (result.testBit (11*j.val))) ⟨i,l⟩

end Rule30.MovingReel.Bloom
