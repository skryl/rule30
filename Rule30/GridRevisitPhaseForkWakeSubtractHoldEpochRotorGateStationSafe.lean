import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationField

/-!
Prehistory in the periodic field. Neither the plate, nor a rest
section, nor their joints can contain the 23-bit stationary marker.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open HiddenTile (Strip)
open HiddenFollow.Phase.Rest (body)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4700
set_option exponentiation.threshold 520

def marker : Nat := 0xd03a2
def Hit (x : Row) (i : Int) := Strip x i 23 marker
def slab (p : Nat) := 2^272*body (19+p)+Table.layer (25+p)
def pair (p : Nat) := 2^246*body (p+10)+body p

open Plan.Packed (ones ones_bit)

-- A set bit records a starting position where at least one
-- required marker cell disagrees. One shift checks every start.
def misses (a n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => misses a n k ||| ((a >>> k) ^^^ (if marker.testBit k then ones n else 0))

def clear (a n : Nat) := (misses a n 23 &&& ones n) == ones n

theorem excludes {a n i : Nat} (h : clear a n=true) (l : i<n) :
    (a >>> i)%2^23≠marker := by
  intro bad
  have q (k : Nat) (p : k≤23) : (misses a n k).testBit i=false := by
    induction k with
    | zero => simp [misses]
    | succ k ih =>
      have t := congrArg (fun v : Nat => v.testBit k) bad
      dsimp only at t
      rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : k<23),Bool.true_and,
        Nat.testBit_shiftRight,Nat.add_comm i k] at t
      rw [misses,Nat.testBit_or,ih (by omega),Bool.false_or,Nat.testBit_xor,
        Nat.testBit_shiftRight,t]
      cases marker.testBit k <;> simp [l]
  have z := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp h)
  dsimp only at z
  rw [Nat.testBit_and,q _ (by omega),ones_bit,decide_eq_true l] at z
  contradiction

theorem clearPlate : ∀p : Fin 68,clear (slab p.val) 272=true := by decide +kernel
theorem clearRest : ∀p : Fin 34,clear (pair p.val) 246=true := by decide +kernel

variable {x : Row} {i j : Int} {n m u v t : Nat}

theorem joint (a : Strip x i n u) (b : Strip x (i+↑n) m v) (h : u<2^n) :
    Strip x i (n+m) (2^n*v+u) := by
  have z : Strip x (i+↑n-↑n) n u := by rwa [Int.add_sub_cancel]
  have y := HiddenTile.Pace.join z b h
  rwa [Int.add_sub_cancel] at y

theorem window (a : Strip x i n u) (l : i≤j) (r : j+23≤i+↑n) (e : Hit x j) :
    (u >>> (j-i).toNat)%2^23=marker := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases z : k<23
  · rw [decide_eq_true z,Bool.true_and,Nat.testBit_shiftRight,←a _ (by omega),
      show i+↑((j-i).toNat+k)=j+↑k by omega,e k z]
  rw [decide_eq_false z,Bool.false_and,Nat.testBit_lt_two_pow (x:=marker) (i:=k)
      (Nat.lt_of_lt_of_le (by decide : marker<2^23) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem Field.silent (h : Field x j t) (l : j≤i) : ¬Hit x i := by
  intro bad
  by_cases r : i<j+272
  · have b : Strip x j (272+246) (slab t) :=
      joint h.1 (by
        change Strip x (j+↑(272:Nat)) 246 (body (19+t))
        simpa only [phase,place,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,
          Int.add_zero] using h.2 0) (Table.stable _).1
    have e := window b l (by omega) bad
    have g := excludes (clearPlate ⟨t%68,by omega⟩) (i:=(i-j).toNat) (by omega)
    dsimp only [slab,body,Table.layer] at g e
    rw [show (19+t%68)%34=(19+t)%34 by omega,show (25+t%68)%68=(25+t)%68 by omega] at g
    exact g e
  let n := block j i
  have il : place j n≤i := by unfold n block place;omega
  have ir : i<place j n+246 := by unfold n block place;omega
  have b : Strip x (place j n) (246+246) (pair (phase n+t)) := by
    apply joint (h.2 n) _ (HiddenFollow.Phase.Rest.parts _).1
    rw [show place j n+↑(246:Nat)=place j (n+1) by unfold place;omega,
      show phase n+t+10=phase (n+1)+t by unfold phase;omega]
    exact h.2 (n+1)
  have e := window b il (by omega) bad
  have g := excludes (clearRest ⟨(phase n+t)%34,by omega⟩) (i:=(i-place j n).toNat) (by omega)
  dsimp only [pair,body] at g e
  rw [Nat.mod_mod,show ((phase n+t)%34+10)%34=(phase n+t+10)%34 by omega] at g
  exact g e

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
