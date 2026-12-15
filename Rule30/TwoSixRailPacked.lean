import Rule30.TwoSixRailBranch

/-!
Evaluate the finite seed without recursive spacetime expansion.
Keep one packed right section and the current return period.
Every one of its comparisons agrees with the unbounded lane.
-/
namespace Rule30.Two.Six.Rail.Packed
open Rotor.Front.Pair.Compass.Bell.Port (Lane)
open Transit.Post (marker)

structure Code where
  a : Int
  p : Nat
  bits : Nat

def origin : Code := ⟨5,64,512⟩

def Code.drop (z : Code) : Code := ⟨z.a-1,z.p+z.p,2*z.bits⟩
def Code.grows (z : Code) := (Packet.evolve (2*z.bits) z.p).testBit 0

def Code.slot (z : Code) :=
  if z.grows then if z.drop.grows then z.drop.drop else z.drop else z

def Code.store (z : Code) (b : Bool) : Code := ⟨z.a-1,z.p,2*z.bits+b.toNat⟩

def Code.write (z : Code) : List Bool → Code
  | [] => z
  | b::w => (z.slot.store b).write w

def Code.row (z : Code) : Row := fun i =>
  if i<z.a then false else z.bits.testBit (i-z.a).toNat

structure Fits (z : Code) (c : Lane) : Prop where
  pos : z.a=c.a
  period : z.p=c.p
  blank : ∀ i<c.a, c.x i=false
  bit : ∀ i : Nat, z.bits.testBit i=c.x (c.a+i)

theorem start : Fits origin base := by
  refine ⟨rfl,rfl,ready.2.2,?_⟩
  intro i
  change Nat.testBit 512 i=marker (5+i)
  rw [show 512=2^9 from rfl,Nat.testBit_two_pow,marker]
  exact decide_eq_decide.mpr (by omega)

variable {z : Code} {c : Lane}
theorem Fits.drop (h : Fits z c) : Fits z.drop c.drop := by
  refine ⟨by simp only [Code.drop,Lane.drop,h.pos],by simp only [Code.drop,Lane.drop,h.period],
    fun i l => h.blank _ (by change i<c.a-1 at l;omega),?_⟩
  intro i
  change (2*z.bits).testBit i=c.x (c.a-1+↑i)
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,h.blank _ (by omega),Nat.testBit_zero]
    exact decide_eq_false (by omega)
  | succ i =>
    rw [Nat.testBit_succ,show 2*z.bits/2=z.bits by omega,h.bit]
    congr 1;omega

theorem Fits.grows (h : Fits z c) : z.grows=c.grows := by
  have g : Packet.Has c.x (c.a-1) (1+2*z.p) (2*z.bits) := fun i _ => h.drop.bit i
  have e := g.after (m:=1) z.p (Nat.le_refl _) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [Code.grows,e,h.period,Lane.grows,h.blank _ (by omega),Bool.xor_false]
  rfl

theorem Fits.slot (h : Fits z c) : Fits z.slot c.slot := by
  rw [Code.slot,Lane.slot,h.grows,h.drop.grows]
  split
  · split
    · exact h.drop.drop
    exact h.drop
  exact h

theorem Fits.store (h : Fits z c) (b : Bool) : Fits (z.store b) (c.store b) := by
  refine ⟨by simp only [Code.store,Lane.store,h.pos],h.period,?_,?_⟩
  · intro i l
    change i<c.a-1 at l
    simp only [Lane.store,if_neg (by omega : ¬i=c.a-1),h.blank _ (by omega : i<c.a)]
  intro i
  simp only [Code.store,Lane.store]
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,if_pos rfl,Nat.testBit_zero]
    cases b <;> simp <;> omega
  | succ i =>
    rw [Nat.testBit_succ,show (2*z.bits+b.toNat)/2=z.bits by cases b <;> simp <;> omega,
      h.bit,if_neg (by omega),show c.a-1+↑(i+1:Nat)=c.a+↑i by omega]

theorem Fits.write (h : Fits z c) (w : List Bool) : Fits (z.write w) (c.write w) := by
  induction w generalizing z c with
  | nil => exact h
  | cons b w ih => exact ih (h.slot.store b)

theorem Fits.exact (h : Fits z c) : z.row=c.x := by
  funext i
  by_cases l : i<c.a
  · rw [Code.row,h.pos,if_pos l,h.blank _ l]
  rw [Code.row,h.pos,if_neg l,h.bit,show c.a+↑(i-c.a).toNat=i by omega]

def build (w : List Bool) := (origin.write w).slot.store true

theorem built (w : List Bool) : (build w).row=(Rail.install w).row :=
  ((start.write w).slot.store true).exact

def patch (w : List Bool) :=
  let z := build w
  List.ofFn fun i : Fin (radius (w.length+1)+1) => z.row (14-↑(radius (w.length+1))+↑i.val)

theorem patch_eq (w : List Bool) : patch w=Rail.encoder.data w := by
  simp only [patch,built,Rail.encoder]
  rfl

def encoder : Encoding := {Rail.encoder with data := patch}

theorem identical : encoder=Rail.encoder := by
  have e : patch=Rail.encoder.data := funext patch_eq
  rw [encoder,e]

end Rule30.Two.Six.Rail.Packed
