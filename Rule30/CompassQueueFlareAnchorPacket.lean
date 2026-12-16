import Rule30.CompassQueueFlareAnchorSignal

/-! The command panel is always the same four physical sites. The finite calculation keeps every possible nine-cell shield profile and both extensions at its eastern edge. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

open Packet (Has evolve)

def westBits (b : Bool) := if b then 0xe8 else 0xa8
def eastBits (a : Bool) (z : Nat) := z ^^^ (if a then 4 else 0)
def data (a b : Bool) (z : Nat) := Plan.Packed.join 1 9 (westBits b) (eastBits a z)

variable {x : Row} {q : Nat}

theorem front (h : Ready x q) (a b : Bool) :
    Has (load x q a b) (atSite q (-3)) 9 (westBits b) := by
  have tab : ∀ v : Bool,∀ i : Fin 9,(westBits v).testBit i.val=
      if i.val=6 then v else bit (74+↑i.val) := by decide +kernel
  intro i l
  have t := tab b ⟨i,l⟩
  dsimp only at t
  rw [t,load,put,if_neg (by unfold atSite;omega : atSite q (-3)+↑i≠atSite q 8),put]
  by_cases e : i=6
  · rw [if_pos e,if_pos (by unfold atSite;omega)]
  rw [if_neg e,if_neg (by unfold atSite;omega),h.west (by unfold atSite;omega)]
  exact same (by unfold atSite;omega)

theorem back (h : Ready x q) (a b : Bool) :
    Has (load x q a b) (atSite q 6) 10 (eastBits a (strip x q)) := by
  intro i l
  rw [eastBits,Nat.testBit_xor,strip,word_bit x _ l,load,put]
  by_cases e : i=2
  · subst i
    rw [show atSite q 6+↑(2:Nat)=atSite q 8 by unfold atSite;omega,
      if_pos rfl,h.bits.2.2.2.2.2.2.1]
    cases a <;> decide
  rw [if_neg (by unfold atSite;omega : atSite q 6+↑i≠atSite q 8),put,if_neg (by unfold atSite;omega : atSite q 6+↑i≠atSite q 3),
    show (if a then (4:Nat) else 0).testBit i=false by
      cases a
      · simp
      rw [if_pos rfl,show (4:Nat)=2^2 by decide,Nat.testBit_two_pow,decide_eq_false (by omega)],
    Bool.xor_false]

theorem packet (h : Ready x q) (a b : Bool) :
    Has (load x q a b) (atSite q (-3)) 19 (data a b (strip x q)) := by
  apply (front h a b).append (m:=10) (b:=eastBits a (strip x q))
  rw [show atSite q (-3)+↑(9:Nat)=atSite q 6 by unfold atSite;omega]
  exact back h a b

def panel (x : Row) (q : Nat) :=
  Drift.pack (x (atSite q 3)) (x (atSite q 4)) (x (atSite q 8)) (x (atSite q 9))
def extracted (u t : Nat) :=
  let z := evolve u t
  Drift.pack (z.testBit (6-t)) (z.testBit (7-t)) (z.testBit (11-t)) (z.testBit (12-t))

theorem visible (h : Ready x q) (a b : Bool) {t : Nat} (l : t≤6) :
    panel (run (load x q a b) t) q=extracted (data a b (strip x q)) t := by
  have p := (packet h a b).after t (m:=19-2*t) (by omega)
  rw [panel,extracted]
  rw [p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega),
    show atSite q (-3)+↑t+↑(6-t:Nat)=atSite q 3 by unfold atSite;omega,
    show atSite q (-3)+↑t+↑(7-t:Nat)=atSite q 4 by unfold atSite;omega,
    show atSite q (-3)+↑t+↑(11-t:Nat)=atSite q 8 by unfold atSite;omega,
    show atSite q (-3)+↑t+↑(12-t:Nat)=atSite q 9 by unfold atSite;omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
