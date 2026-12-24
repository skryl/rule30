import Rule30.CouplerStripeDockEarly

/-! At contact four adjacent physical cells are known. The
only two additional cells needed to check the six-cell marker are
left completely free. -/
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
open Plan.Packed (join)

def value (s : Bits) : Nat := if s.1 then (if s.2 then 10 else 2) else 7
def labelOf (s : Bits) : Nat := if s.1 then 18 else 23

theorem frontBits {x : Row} (h : Prepared x 0) : Has x 12 12 0x16a := by
  have a : ∀i : Fin 12,(0x16a:Nat).testBit i.val=seed (arm 0 false []) (12+↑i.val) :=
    by decide +kernel
  intro i l
  rw [h _ (by omega) (by rw [Splice.position];omega)]
  exact a ⟨i,l⟩

variable {p : Code} {N q : Nat}

theorem incoming (g : p 0=pair) (h : First (Relay.tail p 0) (slot N q)) :
    Has (current (field p 0) (shift N q)) 24 4 (value (p (0+1+slot N q))) := by
  let s := p (0+1+slot N q)
  let y := current (field p 0) (shift N q)
  have z (j : Int) (l : 0≤j) : y (24+j)=
      ray (Relay.row p 0) (date (slot N q)+2) (5+j) := by
    have a := port (field p 0) (shift N q) 0 j
    rw [show 14+shift N q=writeTime (slot N q) from timing N q,aperture _ _ _ _ l] at a
    exact a
  have w := Relay.write h
  rw [g] at w
  have hit : y 24=(!s.1) ∧ y 25=true ∧ y 26=(!s.1) ∧ y 27=(s.1 && s.2) := by
    refine ⟨(z 0 (by decide)).trans (w.first.trans ?_),
      (z 1 (by decide)).trans w.complement.1,(z 2 (by decide)).trans w.complement.2,
      (z 3 (by decide)).trans w.joint⟩
    change (true ^^ (false || s.1))=(!s.1)
    cases s.1 <;> rfl
  change Has y 24 4 (value s)
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · change (value s).testBit 0=y 24
    rw [hit.1,value]
    cases s.1 <;> cases s.2 <;> rfl
  · change (value s).testBit 1=y 25
    rw [hit.2.1,value]
    cases s.1 <;> cases s.2 <;> rfl
  · change (value s).testBit 2=y 26
    rw [hit.2.2.1,value]
    cases s.1 <;> cases s.2 <;> rfl
  change (value s).testBit 3=y 27
  rw [hit.2.2.2,value]
  cases s.1 <;> cases s.2 <;> rfl

def localCode (s : Bits) (v : Nat) := join 1 16 (join 1 12 0x16a (value s)) v

theorem cone {x : Row} {s : Bits} (h : Prepared x 0) (v : Has x 24 4 (value s)) :
    ∃z : Fin 4,Has x 12 18 (localCode s z.val) := by
  let u := Center.Reverse.word x 28 2
  have a : Has x (12+↑(12:Nat)) 4 (value s) := v
  have b : Has x (12+↑(12+4:Nat)) 2 u := fun _ l => Center.word_bit x 28 l
  exact ⟨⟨u,Center.Reverse.short x 28 2⟩,((frontBits h).append a).append b⟩

end Rule30.WriteChain.Dock
