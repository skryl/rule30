import Rule30.CouplerStripeDockGlyph

/-! Check the marker from tick zero. The first fourteen ticks
use only the fixed receiver and empty neighboring slot. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Packet (Has)
open Center.Reverse (word)
open Plan.Packed (join)

abbrev pair : Bits := (true,false)

private theorem westBits (p : Code) (g : p 0=pair) :
    Has (field p 0) (-2) 12 0x245 := by
  have a : word (Splice.west pair 1 0) (-2) 12=0x245 := by decide +kernel
  intro j l
  rw [←a,Center.word_bit _ _ l,west p 0 _ (by rw [originAt];omega),g]

private theorem eastBits (p : Code) (g : p 0=pair) (h : p 1=(false,false)) :
    Has (field p 0) 10 20 0x14515 := by
  have a : ∀i : Fin 20,(0x14515:Nat).testBit i.val=field (quiet pair) 0 (10+↑i.val) :=
    by decide +kernel
  intro i l
  have e : p ((10+↑i-source 1 0)/12).toNat=quiet pair ((10+↑i-source 1 0)/12).toNat := by
    generalize w : ((10+↑i-source 1 0)/12).toNat=j
    rw [originAt] at w
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact g
    exact h
  change (0x14515:Nat).testBit i=_
  rw [show (0x14515:Nat).testBit i=field (quiet pair) 0 (10+↑i) from a ⟨i,l⟩,
    cell _ _ _ (by rw [originAt];omega),cell _ _ _ (by rw [originAt];omega),e]

theorem earliest {p : Code} (g : p 0=pair) (h : p 1=(false,false))
    (t : Nat) (l : t<14) : ¬Hit (label (field p 0) t) := by
  have b := westBits p g
  have a : Has (field p 0) (-2+↑(12:Nat)) 20 0x14515 := eastBits p g h
  have e := (b.append a).after (m:=6) t (by omega)
  have c : ∀u : Fin 14,
      let v := Packet.evolve (join 1 12 0x245 0x14515) u.val%64
      v≠18 ∧ v≠23 := by decide +kernel
  rw [label,show (↑t:Int)-2= -2+↑t by omega,six e]
  exact fun q => q.elim (c ⟨t,l⟩).1 (c ⟨t,l⟩).2

theorem noLabel {p : Code} {u : Nat} (g : p 0=pair) (h : p 1=(false,false))
    (v : Ready (field p 0) pair 0 u) (t : Nat) (l : t≤u) :
    ¬Hit (label (field p 0) t) := by
  by_cases a : t<14
  · exact earliest g h t a
  rw [show t=14+(t-14) by omega,waiting v _ (by omega)]
  exact forbidden _

end Rule30.WriteChain.Dock
