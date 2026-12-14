import Rule30.QuickLibraryCourierReuse

/-!
Past the launch transient, a 321-cell region comes along with the
addressed signal. Three arbitrary higher bits suffice for the entire
next eight-tick update. They agree on every one of the 321 new sites.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

def code (q b : Bool) : Nat :=
  match q,b with
  | false,false => 0x19c4d7bd2e56203b17d1c4bac95f73b393e04020eced1761ca80af92ce9ca07c5d1be04cfcbb426e3
  | false,true  => 0x1fdba98700a8ddee949a2fbc86468f4bc7fb10823a1419dea4a1f76bfcf6c43bd06a17ed0bd5226e3
  | true,false  => 0xe1f47df1fa94bc1c41eb12cd195c6fc395486b3517d648126617cb8ffbff34443ae8d9124964a10f
  | true,true   => 0xdf1db765a8ff21a37462ad57e283e070f978fe4395a7d9a61b8950afce3642a2ebe80d0d9f55e10f

structure Wide (x : Row) (t : Nat) (j : Int) (q b : Bool) : Prop extends Ready x t j q b where
  data : Has x j 321 (code q b)

def longWord (q b : Bool) := join 1 16 0xe07 (code q b)

private theorem check (q b : Bool) (u : Fin 8) :
    (Packet.evolve (join 1 337 (longWord q b) u.val) 8 >>> 3) % 2^321=
      code (!q) (send q b) := by
  decide +revert +kernel

variable {x : Row} {t : Nat} {j : Int} {q b : Bool}

theorem Wide.frame (h : Wide x t j q b) : Has x (j-16) 337 (longWord q b) := by
  have a : Has x (j-16) 16 0xe07 := floor h.aligned h.clear (by decide +kernel)
  refine a.append (m:=321) ?_
  rw [show j-16+↑(16:Nat)=j by omega]
  exact h.data

set_option exponentiation.threshold 400 in
theorem Wide.next (h : Wide x t j q b) :
    Wide (moving x 8) (t+8) (j-13) (!q) (send q b) := by
  let y := fun i : Nat => x (j-16+↑(337:Nat)+↑i)
  have a : Has x (j-16+↑(337:Nat)) 3 (pack y 3) := by
    intro i hi
    simp [pack_bit,hi,y]
  have u : pack y 3<8 := pack_lt _ _
  have r := check q b ⟨_,u⟩
  dsimp only at r
  refine ⟨h.toReady.next,fun i hi => ?_⟩
  rw [←r,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    (h.frame.append a).after (m:=324) 8 (by decide) _ (by omega),moving,
    show j-16+↑(8:Nat)+↑(3+i:Nat)=j-13+↑i+↑(8:Nat) by omega]

theorem Wide.go (h : Wide x t j q b) (k : Nat) :
    Wide (moving x (8*k)) (t+8*k) (edge j k) (turn q k) (carry q b k) := by
  induction k with
  | zero => simpa [turn,carry,edge]
  | succ k ih =>
    rw [Nat.mul_succ,moving_add,←Nat.add_assoc,edge_next,turn,carry]
    exact ih.next

end Rule30.Quick.Seven.Library.Courier
