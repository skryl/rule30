import Rule30.DoubleTapeCascadeAlarm

/-! A packed exclusion certificate over all 4,064 possible offsets
of the repeating zero profile and its entire finite suffix. It tests
every clock phase, including all ticks between stages. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler
set_option Elab.async false

namespace Window

private def extended := 56225 ||| (key <<< 16)

private def matchMask (x w : Nat) : Nat → Nat
  | 0 => mask 4304
  | k+1 =>
    let u := x >>> k
    (if w.testBit k then u else u ^^^ mask 4304) &&& matchMask x w k

private theorem appears (x w i n : Nat) (bound : i<4304)
    (h : ∀ k<n, x.testBit (i+k)=w.testBit k) :
    (matchMask x w n).testBit i=true := by
  induction n with
  | zero =>
    rw [matchMask,show mask 4304=Rule30.Plan.Packed.ones 4304 by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true bound]
  | succ n ih =>
    rw [matchMask,Nat.testBit_and,ih (fun _ hk => h _ (by omega)),Bool.and_true]
    split
    · rw [Nat.testBit_shiftRight,Nat.add_comm,h _ (by omega)]
      assumption
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm,h _ (by omega),
      show mask 4304=Rule30.Plan.Packed.ones 4304 by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true bound]
    simp_all

/-- A reusable finite all-phase exclusion test for a sixteen-bit word. -/
def Excludes (w : Nat) := ∀ r : Fin 8, matchMask (evolve extended r.val) w 16=0

instance (w : Nat) : Decidable (Excludes w) := by unfold Excludes;infer_instance

private theorem bits : Fits ether (-4320) 4320 extended := by
  apply Fits.join (m:=16) (n:=4304) (by
    intro i hi
    have a (k : Fin 16) : ether (-4320+k.val)=(56225:Nat).testBit k.val := by
      decide +revert +kernel
    exact a ⟨i,hi⟩) _ (by decide)
  intro i hi
  rw [ether,if_neg (by omega),show ((-4320:Int)+↑(16:Nat)+i+4304).toNat=i by omega]

private theorem absent {w : Nat} (exclude : Excludes w) (i : Int) (r : Nat) (small : r<8) (early : i< -16)
    (room : i+15+2*r<0) : ¬ Fits (frame ether r) i 16 w := by
  let k := if i< -4320 then ((i+4320)%4064).toNat else (i+4320).toNat
  have bound : k<4304 := by unfold k;split <;> omega
  let b := i-↑k
  let z : Row := fun a => extended.testBit (a-b).toNat
  have packed : Packed z b extended := by
    intro a
    unfold z
    rw [show (b+↑a-b).toNat=a by omega]
  have same (a : Int) (lo : i≤a) (hi : a≤i+15+2*r) : ether a=z a := by
    unfold z
    have lt : (a-b).toNat<4320 := by unfold b k;split <;> omega
    rw [←bits _ lt,show (-4320:Int)+↑(a-b).toNat=a-b-4320 by unfold b;omega]
    by_cases e : i< -4320
    · have rem : (b+4320)%4064=0 := by unfold b k;rw [if_pos e];omega
      have l : a-b-4320< -224 := by unfold b k;rw [if_pos e];omega
      rw [ether.periodic _ (by omega),ether.periodic _ l,
        show (a-b-4320+4304)%4064=(a+4304)%4064 by omega]
    rw [show b= -4320 by unfold b k;rw [if_neg e];omega,
      show a-(-4320)-4320=a by omega]
  intro hit
  have found : (matchMask (evolve extended r) w 16).testBit k=true := by
    apply appears _ _ _ _ bound
    intro m hi
    rw [←packed.after,show b+↑(k+m:Nat)=i+m by unfold b;omega,←hit _ hi]
    exact light_cone (fun a l h => (same a (by omega) (by omega)).symm)
  rw [exclude ⟨r,small⟩] at found
  simp at found

theorem quiet {w : Nat} (exclude : Excludes w) {x : Row} {j i : Int} {r : Nat} (small : r<8) (early : i<j-16)
    (room : i+15+2*r<j)
    (eq : ∀ a, i≤a → a≤i+15+2*r → x a=profile j a) :
    ¬ Fits (frame x r) i 16 w := by
  intro hit
  apply absent exclude (i-j) r small (by omega) (by omega)
  intro k hi
  have a : frame x r (i+k)=frame (shift ether (-j)) r (i+k) := by
    apply light_cone
    intro u lo top
    rw [eq _ (by omega) (by omega),profile,shift,Int.sub_eq_add_neg]
  rw [move,shift,show i+↑k+ -j=i-j+k by omega] at a
  exact a.symm.trans (hit _ hi)

end Window

private theorem noZero : Window.Excludes (word 0) := by decide

theorem quietWindow {x : Row} {j i : Int} {r : Nat} (small : r<8) (early : i<j-16)
    (room : i+15+2*r<j)
    (eq : ∀ a, i≤a → a≤i+15+2*r → x a=profile j a) :
    ¬ Fits (frame x r) i 16 (word 0) :=
  Window.quiet noZero small early room eq

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
