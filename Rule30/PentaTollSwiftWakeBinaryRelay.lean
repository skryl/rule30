import Rule30.PentaTollSwiftWakeBinaryVisit

/-!
The same carry also enters the western clock. The complete first
row through ray eight has only one cell that can depend on the
low inputs. That cell holds the generated low carry. To compare
its two settings, allow only the same single-cell diagnostic as
in the eastern register.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Carrier Clock
set_option Elab.async false
set_option maxHeartbeats 1700000

def stage (a b d e c : Bool) : Row := fun j => withCarry a b d e c 0 (j-1)

def packed (a b c : Bool) : Nat :=
  (if a then if b then 75 else 123 else if b then 19 else 59)+256*c.toNat

def Nine (x : Row) (z : Nat) :=
  Root x ∧ ∀ j : Nat,j<9 → z.testBit j=x j

variable {x y : Row} {z : Nat}

theorem native (a b d e : Bool) : stage a b d e (d && e)=ray (seed a b d e) 1 := by
  funext j
  rw [stage,withCarry,if_pos rfl]
  rfl

theorem flip (a b d e : Bool) :
    stage a b d e (!(d && e))=Stream.flip (ray (seed a b d e) 1) 8 := by
  funext j
  rw [←native,stage,withCarry,if_neg (by cases d <;> cases e <;> decide)]
  change Stream.flip (obtainRow a b d e 0) 7 (j-1)=_
  conv => rhs;unfold Stream.flip
  simp [Stream.flip,stage,withCarry,show j-1=7 ↔ j=8 by omega]

theorem rooted (a b d e : Bool) : Root (seed a b d e) := by
  constructor
  · intro j h;rw [seed,if_neg (by omega)]
  rfl

theorem load (a b d e c : Bool) : Nine (stage a b d e c) (packed a b c) := by
  constructor
  · have r := (rooted a b d e).after 1
    rcases (show c=(d && e) ∨ c= !(d && e) by
      cases c <;> cases d <;> cases e <;> decide) with h|h
    · rw [h,native];exact r
    rw [h,flip]
    exact ⟨fun i v => ((Stream.single _ _).2 i (by omega)).trans (r.blank _ v),
      ((Stream.single _ _).2 _ (by decide)).trans r.high⟩
  intro j h
  have v : ∀ a b d e c : Bool,∀ j : Fin 9,
      (packed a b c).testBit j=(input a b d e c).testBit (13-j.val) := by decide +kernel
  have q := (loaded a b d e c 0).2 (13-j) (by omega)
  rw [show (↑(block 0):Int)+12-↑(13-j:Nat)=↑j-1 by unfold block;omega] at q
  exact (v _ _ _ _ _ ⟨j,h⟩).trans q

theorem soleCarry (a b d e d' e' c c' : Bool) :
    Agree 7 (stage a b d e c) (stage a b d' e' c') ∧
    stage a b d e c 8=c ∧ stage a b d' e' c' 8=c' := by
  have h := load a b d e c
  have g := load a b d' e' c'
  have s : ∀ a b c : Bool,(packed a b c).testBit 8=c := by decide +kernel
  refine ⟨?_,(h.2 8 (by decide)).symm.trans (s _ _ _),
    (g.2 8 (by decide)).symm.trans (s _ _ _)⟩
  intro i l
  by_cases r : i<0
  · rw [h.1.blank _ r,g.1.blank _ r]
  have k : ∀ a b c c' : Bool,∀ i : Fin 8,
      (packed a b c).testBit i=(packed a b c').testBit i := by decide +kernel
  have f := k a b c c' ⟨i.toNat,by omega⟩
  change (packed a b c).testBit i.toNat=(packed a b c').testBit i.toNat at f
  rwa [h.2 _ (by omega),g.2 _ (by omega),Int.toNat_of_nonneg (by omega)] at f

theorem Nine.next (h : Nine x z) : Nine (ray x 1) (Split.move z) := by
  refine ⟨h.1.after 1,?_⟩
  intro j l
  have e (d : Nat) : (z <<< d).testBit j=x ((↑j:Int)-↑d) := by
    rw [Nat.testBit_shiftLeft]
    by_cases a : d≤j
    · simp [a,h.2 _ (show j-d<9 by omega),Int.ofNat_sub a]
    simp [a,h.1.blank _ (show (↑j:Int)-↑d<0 by omega)]
  rw [Split.move,Nat.testBit_xor,Nat.testBit_or,e,e,h.2 _ l,
    show ray x 1 j=localRule (x (j-2)) (x (j-1)) (x j) by
      simpa [ray,run,step] using Carrier.advance x 0 j]
  rfl

theorem Nine.after (h : Nine x z) (t : Nat) :
    Nine (ray x t) (Split.iterate z t % 2^9) := by
  have e (u : Nat) : Nine (ray x u) (Split.iterate z u) := by
    induction u with
    | zero => rw [show ray x 0=x by funext i;simp [ray,run]];exact h
    | succ n ih => rw [Split.iterate,Carrier.add];exact ih.next
  refine ⟨h.1.after _,?_⟩
  intro j l
  rw [Nat.testBit_mod_two_pow,(e t).2 _ l,decide_eq_true l,Bool.true_and]

theorem Nine.agree (a : Nine x z) (b : Nine y z) : Agree 8 x y := by
  intro i l
  by_cases d : i<0
  · rw [a.1.blank _ d,b.1.blank _ d]
  have e := (a.2 i.toNat (by omega)).symm.trans (b.2 i.toNat (by omega))
  rwa [Int.toNat_of_nonneg (by omega)] at e

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
