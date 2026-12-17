import Rule30.TrackKilnUpstream
import Rule30.TrackKilnReturn

/-!
The t=77 gate accepts either independently changed optional record.
A change to a control at t=59 also affects other cells. Replacing
the first operand that early can break the later operation.
-/
namespace Rule30.TrackKiln.Unit.Pair
open Plan Planes Packet
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000

private def altered := toggle (evolve (strip false false false false) 59) 35 1 true

private theorem computed :
    slab (evolve altered 18) 0 16=result true true ∧
    slab (evolve altered 533) 0 2=[false,true] := by
  decide +kernel

theorem Band.fault {w : Word} {i : Nat} (h : Band w i false false false false) :
    let y := change (run (board w) 59) (base i+94) true
    slice (run y 18) (base i+77) 16=result true true ∧
    slice (run y 533) (base i+592) 2=[false,true] := by
  have z : Has (change (run (board w) 59) (base i+94) true) (base i+59) 1072 altered := by
    have x := changeHas (h.loaded.after (m:=1072) 59 (by decide)) 35 true
    rw [show base i+↑(59:Nat)+↑(35:Nat)=base i+94 by omega] at x
    exact x
  have p := slabRead (z.after (m:=16) 18 (by decide)) 0 16 (by decide)
  have q := slabRead (z.after (m:=2) 533 (by decide)) 0 2 (by decide)
  rw [show base i+59+↑(18:Nat)+↑(0:Nat)=base i+77 by omega] at p
  rw [show base i+59+↑(533:Nat)+↑(0:Nat)=base i+592 by omega] at q
  exact ⟨p.trans computed.1,q.trans computed.2⟩

theorem gap :
    let x := board (List.replicate 9 false)
    let y := change (run x 59) 434 true
    slice (run y 18) 417 16=result true true ∧
    slice (run y 533) 932 2=[false,true] ∧
    slice (run y 533) 932 2≠answer true false := by
  have h : Band (List.replicate 9 false) 2 false false false false :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨p,q⟩ := h.fault
  refine ⟨p,q,?_⟩
  exact fun e => (by decide : [false,true]≠answer true false) (q.symm.trans e)

end Rule30.TrackKiln.Unit.Pair
