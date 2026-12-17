import Rule30.TrackKilnGate

/-!
The first data-dependent phase change affects a different record
on the same orbit. This file treats the physical cone. The source
identification of the two output bits is separate.
-/
namespace Rule30.TrackKiln.Unit.Pair
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def change (x : Row) (j : Int) (f : Bool) : Row :=
  fun k => if f=true ∧ k=j then !(x k) else x k

def intervene (x : Row) (i : Nat) (f g : Bool) :=
  change (change x (base i+86) f) (base i+766) g

theorem only (x : Row) (i : Nat) (f g : Bool) (j : Int) :
    intervene x i f g j≠x j ↔
      (f=true ∧ j=base i+86) ∨ (g=true ∧ j=base i+766) := by
  simp only [intervene,change]
  by_cases a : j=base i+86
  · have b : j≠base i+766 := by omega
    cases f <;> simp [a,show base i+86≠base i+766 by omega]
  cases g <;> simp [a]

theorem changeHas {x : Row} {j : Int} {n z : Nat} (h : Has x j n z)
    (k : Nat) (f : Bool) : Has (change x (j+k) f) j n (toggle z k 1 f) := by
  intro p l
  by_cases e : p=k
  · subst p
    cases f <;> simp [change,toggle,Packed.ones,Nat.testBit_xor,Nat.testBit_shiftLeft,h _ l]
  cases f
  · simp [change,toggle,h _ l]
  have r : (↑p:Int)≠↑k := by omega
  by_cases d : k≤p
  · simp [change,toggle,Nat.testBit_xor,Nat.testBit_shiftLeft,d,e,r,h _ l,
      (by omega : p-k≠0)]
    rw [decide_eq_false (by omega),Bool.xor_false]
  simp [change,toggle,Nat.testBit_xor,Nat.testBit_shiftLeft,d,e,r,h _ l]

variable {w : Word} {i : Nat} {a b c d : Bool}

theorem Band.writes (h : Band w i a b c d) :
    run (board w) 77 (base i+86)=a ∧
    run (board w) 77 (base i+766)=b := by
  obtain ⟨p,q,_⟩ := gates a b c d false false
  have r := h.loaded.after (m:=1036) 77 (by decide)
  rw [r 9 (by decide),show base i+↑(77:Nat)+↑(9:Nat)=base i+86 by omega] at p
  rw [r 689 (by decide),show base i+↑(77:Nat)+↑(689:Nat)=base i+766 by omega] at q
  exact ⟨p,q⟩

theorem Band.responds (h : Band w i a b c d) (f g : Bool) :
    slice (run (intervene (run (board w) 77) i f g) 515) (base i+592) 2=
      answer (a ^^ f) (b ^^ g) := by
  have s := h.loaded.after (m:=1036) 77 (by decide)
  have q := changeHas (changeHas s 9 f) 689 g
  rw [show base i+↑(77:Nat)+↑(9:Nat)=base i+86 by omega,
      show base i+↑(77:Nat)+↑(689:Nat)=base i+766 by omega] at q
  have r := slabRead (q.after (m:=2) 515 (by decide)) 0 2 (by decide)
  rw [show base i+↑(77:Nat)+↑(515:Nat)+↑(0:Nat)=base i+592 by omega] at r
  exact r.trans (gates a b c d f g).2.2

theorem Band.ordinary (h : Band w i a b c d) :
    slice (run (board w) 592) (base i+592) 2=answer a b := by
  have q : ∀x : Row,intervene x i false false=x := by
    intro x
    funext j
    simp [intervene,change]
  have y := h.responds false false
  rw [q,←run_add,Bool.xor_false,Bool.xor_false] at y
  exact y

end Rule30.TrackKiln.Unit.Pair
