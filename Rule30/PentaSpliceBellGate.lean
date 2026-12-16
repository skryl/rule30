import Rule30.PentaSpliceTrace
import Rule30.FlarePinMovie

/-! A fixed four-tick adapter for phase 3 and phase 4. The last
packet bit is delivered unchanged at site 3. Every site to its west
matches the nine-bit Flare opening and the clock behind it. -/
namespace Rule30.Penta.Splice.Bell
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
set_option Elab.async false
variable {x y : Row} {a : Int} {d : Bool}

def sample (d : Bool) : Row := fun j => (packet (state d)).testBit j.toNat

/-- This is one constant terminal wall for all lengths, programs,
incoming bits, intervention schedules and eastern continuations. -/
def wall := Pin.install (sample false) 4 3

theorem low (h : Held x wall (state d)) (i : Int) (l : 0≤i) (u : i<8) :
    x i=sample d i := by
  rw [sample,h.data i.toNat (by omega),show (0:Int)+↑i.toNat=i by omega]

theorem shared (h : Held x wall (state d)) (i : Int) (l : i<7) : x i=wall i := by
  by_cases u : i<0
  · exact h.base i u
  rw [low h i (by omega) (by omega),wall,Pin.install,if_neg (by omega)]
  have e : ∀d : Bool,∀i : Fin 7,sample d i.val=sample false i.val := by decide +kernel
  simpa [show (↑i.toNat:Int)=i by omega] using e d ⟨i.toNat,by omega⟩

theorem transfer (h : Held x wall (state d)) : run x 4 3=d := by
  have g : run x 4 3=run (sample d) 4 3 := by
    apply light_cone
    intro j l u
    by_cases q : j<0
    · rw [show j= -1 by omega,h.base _ (by decide),wall,Pin.install,if_neg (by decide)]
      cases d <;> decide +kernel
    exact low h j (by omega) (by omega)
  rw [g]
  cases d <;> decide +kernel

theorem aperture (h : Held x wall (state d)) (j : Int) (l : j<3) :
    run x 4 j=Pin.template 3 j := by
  rw [←Pin.priorAt (sample false) 4 3 j l]
  exact light_cone (fun i _ u => shared h i (by omega))

theorem mapped (q : ∀j : Int,j<3 → y (j+a-3)=Pin.template 3 j) :
    Pin.Port y a := by
  have e (i : Int) (l : i<a) : y i=run (Pin.install (sample false) 4 a) 4 i := by
    have w := q (i-a+3) (by omega)
    rw [show i-a+3+a-3=i by omega] at w
    rw [w,Pin.priorAt _ _ _ _ l]
    simp only [Pin.template,
      show i-a+3<3-9 ↔ i<a-9 by omega,show i-a+3-(3-9)=i-(a-9) by omega]
  have h := Pin.holds (sample false) 4 a
  constructor
  · intro i l
    rw [e i (by omega),h.1 i l]
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j<9
  · rw [word_bit _ _ b,word_bit _ _ b,e _ (by omega)]
  have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g)]

end Rule30.Penta.Splice.Bell
