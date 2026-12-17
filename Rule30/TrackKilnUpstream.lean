import Rule30.TrackKilnTransport

/-!
The right-hand generated record may be changed at any of the first
three writes. Its value reaches the later cross-record gate. A separate
counterexample shows why the left-hand operand needs a new proof
before making a symmetric claim.
-/
namespace Rule30.TrackKiln.Unit.Pair
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

def right17 (z : Nat) (u : Bool) := toggle (evolve z 17) 779 2 u
def right30 (z : Nat) (u v : Bool) := toggle (evolve (right17 z u) 13) 759 2 v
def right59 (z : Nat) (u v r : Bool) := toggle (evolve (right30 z u v) 29) 715 1 r

theorem active (a b c d u v r : Bool) :
    let z := strip a b c d
    let q := b ^^ u ^^ v ^^ r
    let y := evolve (right59 z u v r) 18
    (right17 z u).testBit 780=(b ^^ u) ∧
    (right30 z u v).testBit 760=(b ^^ u ^^ v) ∧
    (right59 z u v r).testBit 715=q ∧
    y.testBit 689=q ∧
    (evolve y 424).testBit 125=q ∧
    slab (evolve (evolve y 424) 91) 0 2=answer a q := by
  decide +revert +kernel

def at17 (x : Row) (i : Nat) (u : Bool) :=
  change (change (run x 17) (base i+796) u) (base i+797) u
def at30 (x : Row) (i : Nat) (u v : Bool) :=
  change (change (run (at17 x i u) 13) (base i+789) v) (base i+790) v
def at59 (x : Row) (i : Nat) (u v r : Bool) :=
  change (run (at30 x i u v) 29) (base i+774) r

private theorem dual {x : Row} {j : Int} {n z : Nat} (h : Has x j n z)
    (k : Nat) (f : Bool) :
    Has (change (change x (j+k) f) (j+↑(k+1:Nat)) f) j n (toggle z k 2 f) := by
  have t := changeHas (changeHas h k f) (k+1) f
  have eq : toggle (toggle z k 1 f) (k+1) 1 f=toggle z k 2 f := by
    apply Nat.eq_of_testBit_eq
    intro p
    have flip (v m : Nat) : (toggle v m 1 f).testBit p=
        if f=true ∧ p=m then !(v.testBit p) else v.testBit p := by
      cases f
      · simp [toggle]
      by_cases e : p=m
      · subst p;simp [toggle,Nat.testBit_xor,Nat.testBit_shiftLeft,Packed.ones]
      by_cases g : m≤p
      · simp [toggle,Nat.testBit_xor,Nat.testBit_shiftLeft,g,e]
        rw [decide_eq_false (by omega),Bool.xor_false]
      simp [toggle,Nat.testBit_xor,Nat.testBit_shiftLeft,g,e]
    rw [flip,flip]
    cases f
    · simp [toggle]
    simp only [toggle,if_pos rfl,Nat.testBit_xor,Nat.testBit_shiftLeft,Packed.ones_bit]
    by_cases e : p=k
    · subst p;simp [Packed.ones]
    by_cases g : p=k+1
    · subst p;simp [show k+1-k=1 by omega]
    by_cases l : k≤p
    · simp [l,e,g,show ¬p-k<2 by omega]
    simp [l,e,g]
  rw [←eq];exact t


variable {w : Word} {i : Nat} {a b c d : Bool}

theorem Band.feed (h : Band w i a b c d) (u v r : Bool) :
    let x := board w
    let y := run (at59 x i u v r) 18
    let q := b ^^ u ^^ v ^^ r
    at17 x i u (base i+797)=(b ^^ u) ∧
    at30 x i u v (base i+790)=(b ^^ u ^^ v) ∧
    at59 x i u v r (base i+774)=q ∧
    y (base i+766)=q ∧
    run y 424 (base i+626)=q ∧
    slice (run y 515) (base i+592) 2=answer a q := by
  let z := strip a b c d
  have h1 : Has (at17 (board w) i u) (base i+17) 1156 (right17 z u) := by
    have t := dual (h.loaded.after (m:=1156) 17 (by decide)) 779 u
    rw [show base i+↑(17:Nat)+↑(779:Nat)=base i+796 by omega,
      show base i+↑(17:Nat)+↑(779+1:Nat)=base i+797 by omega] at t
    exact t
  have h2 : Has (at30 (board w) i u v) (base i+30) 1130 (right30 z u v) := by
    have t := dual (h1.after (m:=1130) 13 (by decide)) 759 v
    rw [show base i+17+↑(13:Nat)=base i+30 by omega,
      show base i+30+↑(759:Nat)=base i+789 by omega,
      show base i+30+↑(759+1:Nat)=base i+790 by omega] at t
    exact t
  have h3 : Has (at59 (board w) i u v r) (base i+59) 1072 (right59 z u v r) := by
    have t := changeHas (h2.after (m:=1072) 29 (by decide)) 715 r
    rw [show base i+30+↑(29:Nat)=base i+59 by omega,
      show base i+59+↑(715:Nat)=base i+774 by omega] at t
    exact t
  have h4 := h3.after (m:=1036) 18 (by decide)
  rw [show base i+59+↑(18:Nat)=base i+77 by omega] at h4
  have h5 := h4.after (m:=188) 424 (by decide)
  rw [show base i+77+↑(424:Nat)=base i+501 by omega] at h5
  have h6 := slabRead (h5.after (m:=2) 91 (by decide)) 0 2 (by decide)
  rw [show base i+501+↑(91:Nat)+↑(0:Nat)=base i+592 by omega,←run_add] at h6
  have p := active a b c d u v r
  dsimp only at p
  rw [h1 780 (by decide),h2 760 (by decide),h3 715 (by decide),h4 689 (by decide),
    h5 125 (by decide),←h6,
    show base i+17+↑(780:Nat)=base i+797 by omega,
    show base i+30+↑(760:Nat)=base i+790 by omega,
    show base i+59+↑(715:Nat)=base i+774 by omega,
    show base i+77+↑(689:Nat)=base i+766 by omega,
    show base i+501+↑(125:Nat)=base i+626 by omega] at p
  exact p

end Rule30.TrackKiln.Unit.Pair
