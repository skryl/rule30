import Rule30.CompassBellGate
import Rule30.WatchHeadPilotEncode
import Rule30.TransitStrideStay

/-!
The upper Bell NOR gate keeps its original period. Change nine
transition cells and bias the upper clock by 96 ticks. A return
now requires the twelve blank cells immediately below ray zero to
be present. This local guard singles out one tick in 416.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
open Ruler (frame)
open Transit.Stride (Repeat)
open Packet (Has agree)

def seed : Row := fun i =>
  if i<0 then false else
  if i<9 then (0x18b:Nat).testBit i.toNat else HeadPilot.tail (i+110*96)

def Clear (t d : Nat) :=
  (∀ i : Int, -↑d≤i → i<0 → frame seed t i=false) ∧ frame seed t 0=true

theorem edge : Center.Edge seed 0 :=
  ⟨by decide,fun _ hi => if_pos hi⟩

theorem upper (t : Nat) (i : Int) (h : 9≤i) :
    frame seed t i=frame HeadPilot.seed (96+t) i := by
  rw [Ruler.add]
  apply Ruler.same (a:=9) _ _ _ h
  intro j hj
  rw [seed,if_neg (by omega),if_neg (by omega),HeadPilot.rotate _ _ (by omega)]
  rfl

private def word : Nat :=
  0x144681cc7dbab09da122a6792cfdaee3f9c1288d0398fb75613b42454cf259fb5dc7f382511a0731f6eac276848a99e4b3f6bb8fe704a2340e63edd584ed091533c967ed771fce0944681cc7dbab09da122a6792cfdaee3f9c1288d0398fb75613b42454cf259fb5d8b000

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem support : Has seed (-12) 853 word := by
  have c : ∀ i : Fin 853, word.testBit i.val=seed (-12+↑i.val) := by decide +kernel
  exact fun i h => c ⟨i,h⟩

set_option maxRecDepth 16000 in
theorem reset : Repeat seed 416 (-12) := by
  intro j hj
  by_cases h : 9≤j
  · rw [upper _ _ h,HeadPilot.mod26 _ _ (by omega)]
    have p := upper 0 j h
    rw [Ruler.origin,HeadPilot.mod26 _ _ (by omega)] at p
    exact p.symm
  have f : Has (frame seed 416) (-12) 21 word :=
    (Quad.Glider.after support 416 (m:=21) (by decide)).replace
      (Nat.le_refl _) (by decide +kernel)
  have e := (f (j+12).toNat (by omega)).symm.trans (support _ (by omega))
  rwa [show (-12:Int)+↑(j+12).toNat=j by omega] at e

private def misses (x : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let y := Plan.Packed.update 1 x
    (!agree 13 y 4096) && misses y k

private theorem excludes {x n t : Nat} (c : misses x n=true) (p : 0<t) (l : t≤n) :
    agree 13 (Packet.evolve x t) 4096=false := by
  induction n generalizing x t with
  | zero => omega
  | succ n ih =>
    rw [misses] at c
    rw [Bool.and_eq_true,Bool.not_eq_true'] at c
    cases t with
    | zero => omega
    | succ t =>
      rw [Packet.evolve]
      by_cases a : t=0
      · rw [a,Packet.evolve]
        exact c.1
      exact ih c.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked : misses word 415=true := by decide +kernel

private theorem detected {t : Nat} (h : Clear t 12) :
    agree 13 (Packet.evolve word (t%416)) 4096=true := by
  have g := Quad.Glider.after support (t%416) (m:=13) (by omega)
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,Plan.Packed.ones_bit]
  by_cases hi : i<13
  · rw [decide_eq_true hi,Bool.and_true,Bool.and_true,g i hi,
      ←reset.modulo _ _ (by omega),show (4096:Nat)=2^12 by decide,Nat.testBit_two_pow]
    by_cases e : 12=i
    · rw [decide_eq_true e,show (-12:Int)+↑i=0 by omega,h.2]
    rw [decide_eq_false e,h.1 _ (by omega) (by omega)]
  rw [decide_eq_false hi,Bool.and_false,Bool.and_false]

theorem phase (t : Nat) : Clear t 12 ↔ 416 ∣ t := by
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    by_cases m : t%416=0
    · exact m
    have a := excludes (t:=t%416) checked (by omega) (by omega)
    rw [detected h] at a
    contradiction
  rintro ⟨n,rfl⟩
  have h := reset.multiple n
  exact ⟨fun i lo hi => (h i (by omega)).trans (edge.2 i hi),
    (h _ (by decide)).trans edge.1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
