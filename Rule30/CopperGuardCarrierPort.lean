import Rule30.CopperGuardCarrierWrite
import Rule30.Packet

/-!
A local contact for the five-bit report. The 18 companions in
the interval from -13 to 5 are fixed, while the center site is
the operand. No condition is imposed outside that interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Plan.Packed (pack pack_bit pack_lt join)
open Packet (Has evolve)

def port (b : Bool) : Nat := if b then 0x4b652 else 0x49652

def history (b : Bool) : Nat := if b then 0x3885 else 0x3d1a

set_option maxHeartbeats 12000000 in
theorem lookup : ∀ b : Bool, ∀ y : Fin 256, ∀ i : Fin 14,
    (evolve (join 1 19 (port b) y.val) i.val).testBit (13-i.val)=
    (history b).testBit i.val := by
  decide +kernel

theorem portResponse {x : Row} {b : Bool} (h : Has x (-13) 19 (port b)) :
    ∀ i<14, run x i 0=(history b).testBit i := by
  let f := fun n : Nat => x (-13+↑(19:Nat)+↑n)
  have c : Has x (-13+↑(19:Nat)) 8 (pack f 8) := by
    intro i hi
    rw [pack_bit,decide_eq_true hi,Bool.true_and]
  intro i l
  have k := (h.append c).after (m:=14-i) i (by omega) (13-i) (by omega)
  rw [show -13+(↑i:Int)+↑(13-i:Nat)=0 by omega] at k
  exact k.symm.trans (lookup b ⟨pack f 8,pack_lt f 8⟩ ⟨i,l⟩)

def listen (x : Row) (t : Nat) := report (fun i => run x (t+i) 0)

theorem checkWindow : ∀ b a c : Bool, ∀ t : Fin 12,
    report (fun i =>
      if t.val+i<14 then (history b).testBit (t.val+i)
      else if t.val+i=14 then a else c)=(decide (t.val=9) && b) := by
  decide +kernel

theorem short {x : Row} {b : Bool} (h : Has x (-13) 19 (port b)) (t : Nat) (l : t<12) :
    listen x t=true ↔ t=9 ∧ b=true := by
  let z := fun i : Nat => if t+i<14 then (history b).testBit (t+i)
    else if t+i=14 then run x 14 0 else run x 15 0
  have g (i : Nat) (k : i≤4) : run x (t+i) 0=z i := by
    unfold z
    split
    · exact portResponse h _ (by omega)
    split <;> congr <;> omega
  have e : listen x t=report z := by
    unfold listen report
    simp only [g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide)]
  have v : report z=(decide (t=9) && b) := checkWindow b _ _ ⟨t,l⟩
  rw [e,v,Bool.and_eq_true,decide_eq_true_iff]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
