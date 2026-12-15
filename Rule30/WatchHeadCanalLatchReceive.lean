import Rule30.WatchHeadCanalLatchGate

/-! Couple the final three-state comparison to the stationary
oscillator. The same western state carries the complete two-date
test whether or not either intervention occurs. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Center.Reverse (word short)
open Center (word_bit)
open Dual.Guard (Pass same)
open Flare (Key.load)
set_option maxRecDepth 4500

def point (t : Nat) := Oscillator.pin t+4
def line (t : Nat) : Row := fun i =>
  (inlet true false).testBit (i-(point t-16)).toNat
def pad (t : Nat) := Flare.Key.load (line t) 12 (Oscillator.count t) true

theorem full (t : Nat) : word (pad t) (point t-16) 25=inlet true false := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<25
  · rw [word_bit _ _ h]
    have q := Flare.Key.saved (line t) 12 (Oscillator.count t) true 0 (point t-16+↑j)
      (by change Oscillator.pin t-↑(12:Nat)+↑(0:Nat)≤_;unfold point;omega)
    rw [run,run] at q
    rw [pad,q,line,show point t-16+↑j-(point t-16)=↑j by omega,show (↑j:Int).toNat=j by omega]
  have q := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) q),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : inlet true false<2^25) q)]

theorem packet (t : Nat) : word (pad t) (point t-16) 16=0x6a08 := by
  rw [←Dual.Guard.crop _ _ (show 16≤25 by decide),full]
  decide +kernel

theorem quiet (t : Nat) : word (run (pad t) 8) (point t-8) 9=0 := by
  have q := Dual.Guard.move (pad t) (point t-16) 8 (n:=9) (w:=25) (by decide)
  rw [show point t-16+↑(8:Nat)=point t-8 by omega,full] at q
  rw [q]
  decide +kernel

variable {t : Nat} {x : Row} {a b : Bool}

theorem bottom (w : ∀i<point t,x i=pad t i) (e f : Bool) :
    ∀i<point t-8,gate x (point t) e f i=run (pad t) 8 i := by
  have l : ∀i<point t,edit x (point t) e i=pad t i :=
    fun i g => (west _ _ e i g).trans (w i g)
  have u : ∀i<point t-4,middle x (point t) e f i=run (pad t) 4 i := by
    intro i g
    rw [middle,west _ _ _ _ (by omega)]
    exact (Sluice.ordinary _ (point t) 4).west (x:=pad t) l 4 (by decide) i g
  intro i h
  rw [show 8=4+4 from rfl,run_add]
  exact (Sluice.ordinary _ (point t-4) 4).west (x:=run (pad t) 4) u 4 (by decide) i (by omega)

theorem clear (t : Nat) : Sluice.Clear (run (pad t) 8) (point t) 4 := by
  intro i l u
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=point t-8+↑j := ⟨(i-(point t-8)).toNat,by omega⟩
  rw [←word_bit (run (pad t) 8) (point t-8) (show j<9 by omega),quiet,Nat.zero_testBit]

theorem compare (w : ∀i<point t,x i=pad t i) (q : word x (point t) 9=profile a b)
    (e f : Bool) :
    (∀i<point t,gate x (point t) e f i=run (pad t) 8 i) ∧
    gate x (point t) e f (point t)=answer a b e f := by
  have r : word x (point t-16) 16=0x6a08 := by
    rw [same (y:=pad t) (fun i _ l => w i (by omega)),packet]
  have s := opened e f r q
  constructor
  · intro i l
    by_cases h : i<point t-8
    · exact bottom w e f i h
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=point t-8+↑j := ⟨(i-(point t-8)).toNat,by omega⟩
    rw [clear t _ (by omega) l,←word_bit (gate x (point t) e f) (point t-8) (show j<9 by omega),s]
    have z : (256*(answer a b e f).toNat).testBit j=false := by
      cases answer a b e f
      · simp
      rw [Bool.toNat_true,Nat.mul_one,show 256=2^8 from rfl,Nat.testBit_two_pow,decide_eq_false (by omega)]
    exact z
  have y := word_bit (gate x (point t) e f) (point t-8) (show 8<9 by decide)
  rw [s,show point t-8+↑(8:Nat)=point t by omega] at y
  rw [←y]
  cases answer a b e f <;> decide

theorem pass (w : ∀i<point t,x i=pad t i) (q : word x (point t) 9=profile a b)
    (e f : Bool) : Pass t (middle x (point t) e f) 8 (answer a b e f) := by
  obtain ⟨h,k⟩ := compare w q e f
  have c := Sluice.ordinary (gate x (point t) e f) (point t) 4
  rw [show 8=4+4 from rfl] at *
  unfold Pass
  rw [run_add]
  constructor
  · apply Flare.Key.preserved (Flare.Key.opens (line t) 12 (Oscillator.count t) true)
    intro i hi
    change i<Oscillator.pin t at hi
    have z := c.west (x:=run (pad t) 8) h 4 (by decide) i (by unfold point;omega)
    rw [←run_add] at z
    exact z
  have z := c.transmit (x:=run (pad t) 8) h (clear t)
  rw [show point t-↑(4:Nat)=Oscillator.pin t by unfold point;omega,run] at z
  exact z.trans k

end Rule30.Cable.Latch
