import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteAny

/-!
After the alert, compare five sites a tick with one of two eventually constant reference streams.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The first ten groups use a finite table. In the stationary part
the five-bit word just alternates. Bits are ordered east to west. -/
def key (p : Bool) (w : Nat) : Nat :=
  if p then
    match w with
    | 0 => 30 | 1 => 11 | 2 => 21 | 3 => 6 | 4 => 17
    | 5 => 4 | 6 => 18 | 7 => 30 | 8 => 19 | _ => 10
  else
    match w with
    | 0 => 18 | 1 => 27 | 2 => 20 | 3 => 0 | 4 => 22 | 5 => 4 | 6 => 31 | _ => 21

def ray (w : Nat) := 123+5*w
def clock (p : Bool) (w : Nat) : Tape := steps (cycle p.toNat) (49+w)

def core := 0x5555555555555555555555555555555555555558f155555555555555555556ecbf5171df
def state (p : Bool) (w : Nat) :=
  Repeat.manyBits (List.replicate (49+w) cold)
    (Repeat.manyBits (train pulse [] p.toNat) core)

theorem given (i : Nat) (l : i<288) : seed i=core.testBit i := by
  have v : ∀j : Fin 288,seed j.val=core.testBit j.val := by decide +kernel
  exact v ⟨i,l⟩

theorem fixed (p : Bool) (w i : Nat) (l : i<288) :
    clock p w i=(state p w).testBit i := by
  have a (j : Nat) (e : j<288) :
      cycle p.toNat j=(Repeat.manyBits (train pulse [] p.toNat) core).testBit j := by
    rw [cycle,fillLocalMany given _ _ e,Repeat.many_ok]
  rw [clock,coldTrace,fillLocalMany a _ _ l,Repeat.many_ok,state]

theorem settles (p : Bool) : tail (clock p 10) 169 (!p) := by
  intro i l
  by_cases f : i<288
  · have v : ∀b : Bool,∀j : Fin 288,169≤j.val →
        (state b 10).testBit j.val=stripe (!b) j.val := by decide +kernel
    rw [fixed _ _ i f]
    exact v p ⟨i,f⟩ l
  have q := far (outsideSeed p.toNat) (List.replicate (49+10) cold)
  rw [List.length_replicate,←coldTrace] at q
  have e : (odd p.toNat ^^ odd (49+10))=(!p) := by cases p <;> rfl
  rw [e] at q
  exact q i (by cases p <;> simp <;> omega)

theorem late (p : Bool) (w : Nat) :
    tail (clock p (10+w)) (169+2*w) ((!p) ^^ odd w) := by
  have q := far (settles p) (List.replicate w cold)
  rw [List.length_replicate,←coldTrace,clock,←steps_add,Nat.add_assoc] at q
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
