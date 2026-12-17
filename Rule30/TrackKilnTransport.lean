import Rule30.TrackKilnRelay

/-!
Transport of the optional X(1) between two active lanes of the pulse
array. All single-site switches can act on the same run in sequence.
They are diagnostic, with the ordinary orbit as their all-low case.
-/
namespace Rule30.TrackKiln.Unit.Pair
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def at98 (x : Row) (i : Nat) (f g : Bool) :=
  run (intervene (run x 77) i f g) 21
def at306 (x : Row) (i : Nat) (f g r : Bool) :=
  run (change (at98 x i f g) (base i+758) r) 208
def at501 (x : Row) (i : Nat) (f g r s : Bool) :=
  run (change (at306 x i f g r) (base i+675) s) 195
def at592 (x : Row) (i : Nat) (f g r s t : Bool) :=
  run (change (at501 x i f g r s) (base i+626) t) 91

variable {w : Word} {i : Nat} {a b c d : Bool}

theorem Band.carried (h : Band w i a b c d) (f g r s t : Bool) :
    let x := board w
    let u := a ^^ f
    let v := b ^^ g
    at98 x i f g (base i+107)=u ∧ at98 x i f g (base i+758)=v ∧
    at306 x i f g r (base i+315)=u ∧ at306 x i f g r (base i+675)=(v ^^ r) ∧
    at501 x i f g r s (base i+510)=u ∧ at501 x i f g r s (base i+626)=(v ^^ r ^^ s) ∧
    slice (at592 x i f g r s t) (base i+592) 2=answer u (v ^^ r ^^ s ^^ t) := by
  let z := test (evolve (strip a b c d) 77) f g
  have z0 := changeHas (changeHas (h.loaded.after (m:=1036) 77 (by decide)) 9 f) 689 g
  rw [show base i+↑(77:Nat)+↑(9:Nat)=base i+86 by omega,
      show base i+↑(77:Nat)+↑(689:Nat)=base i+766 by omega] at z0
  have z1 : Has (at98 (board w) i f g) (base i+98) 994 (wave1 z) := by
    have l := z0.after (m:=994) 21 (by decide)
    rw [show base i+↑(77:Nat)+↑(21:Nat)=base i+98 by omega] at l
    exact l
  have z2 : Has (at306 (board w) i f g r) (base i+306) 578 (wave2 z r) := by
    have l := (changeHas z1 660 r).after (m:=578) 208 (by decide)
    rw [show base i+98+↑(660:Nat)=base i+758 by omega,
      show base i+98+↑(208:Nat)=base i+306 by omega] at l
    exact l
  have z3 : Has (at501 (board w) i f g r s) (base i+501) 188 (wave3 z r s) := by
    have l := (changeHas z2 369 s).after (m:=188) 195 (by decide)
    rw [show base i+306+↑(369:Nat)=base i+675 by omega,
      show base i+306+↑(195:Nat)=base i+501 by omega] at l
    exact l
  have z4 : Has (at592 (board w) i f g r s t) (base i+592) 6 (wave4 z r s t) := by
    have l := (changeHas z3 125 t).after (m:=6) 91 (by decide)
    rw [show base i+501+↑(125:Nat)=base i+626 by omega,
      show base i+501+↑(91:Nat)=base i+592 by omega] at l
    exact l
  have q := chain a b c d f g r s t
  dsimp only at q
  rw [z1 9 (by decide),z1 660 (by decide),z2 9 (by decide),z2 369 (by decide),
    z3 9 (by decide),z3 125 (by decide),←slabRead z4 0 2 (by decide),
    show base i+98+↑(9:Nat)=base i+107 by omega,
    show base i+98+↑(660:Nat)=base i+758 by omega,
    show base i+306+↑(9:Nat)=base i+315 by omega,
    show base i+306+↑(369:Nat)=base i+675 by omega,
    show base i+501+↑(9:Nat)=base i+510 by omega,
    show base i+501+↑(125:Nat)=base i+626 by omega,
    show base i+592+↑(0:Nat)=base i+592 by omega] at q
  exact q

theorem Band.contacts (h : Band w i a b c d) :
    let x := board w
    run x 98 (base i+107)=a ∧ run x 98 (base i+758)=b ∧
    run x 306 (base i+315)=a ∧ run x 306 (base i+675)=b ∧
    run x 501 (base i+510)=a ∧ run x 501 (base i+626)=b ∧
    slice (run x 592) (base i+592) 2=answer a b := by
  have u : ∀(x : Row) (j : Int),change x j false=x := by
    intro x j
    funext m
    simp [change]
  have q := h.carried false false false false false
  simp only [at592,at501,at306,at98,intervene,u,←run_add,Bool.xor_false] at q
  exact q

end Rule30.TrackKiln.Unit.Pair
