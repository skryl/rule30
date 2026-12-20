import Rule30.LampStopMeterOverflowPort
import Rule30.LampStopBorrowToggleContactRun
import Rule30.Locality

/-!
The three-bit register can initiate a stationary controller through
one generated bit. A shared region upstream of the contact excludes
the 28-cell probe before activation, even under a high-result edit.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow.Station
open LampStop.Borrow.Toggle
open HiddenTile (Strip)
open HiddenTile.Birch (sameRewind)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 80000000

def row (c : Choice) (y : Row) (k : Nat) := mount c 7 (Contact.launch y) k
def sent (c : Choice) (k : Nat) := c.bit k ^^ c.accept
def trial (c : Choice) (y : Row) (k : Nat) := edited (row c y k) 7 true

private def fixed (c : Choice) := match c.mode with
  | .wrap => if c.accept then 0x65cf0103548a9ca30c else 0x65cf010b3b4195a88a
  | .high => if c.accept then 0x3e5d3e3400bd9f4451 else 0x3e5d3e33653cd2dea7

private def sample : Row := fun i => Contact.patch.testBit (i+120).toNat

private theorem check (c : Choice) : ∀i : Fin 72,
    mount c 7 sample 0 (-65+↑i.val)=(fixed c).testBit i.val := by
  rcases c with ⟨_ | _, _ | _⟩ <;> decide +kernel

private theorem prepared (c : Choice) (y : Row) (k : Nat) :
    Strip (row c y k) (-65) 72 (fixed c) := by
  intro i l
  have a := duration c
  rw [row,Overflow.independent _ _ _ k 0 _ (by omega) (by omega) (by omega),
    ←show mount c 7 sample 0 (-65+↑i)=(fixed c).testBit i from check c ⟨i,l⟩,
    mount,mount]
  split
  · rw [HiddenTile.Restart.under,HiddenTile.Restart.under]
    apply sameRewind
    intro r p
    have q := Contact.packed y (7-↑r-1+120:Int).toNat (by omega)
    rw [show -120+↑(7-↑r-1+120:Int).toNat=7-↑r-1 by omega] at q
    exact q
  rfl

private theorem noMatch (c : Choice) : ∀t : Fin 30,¬∀j : Fin 13,
    (HiddenTile.Relay.play (fixed c) t.val).testBit (29+j.val-t.val)=
      Probe.marker.testBit j.val := by
  rcases c with ⟨_ | _, _ | _⟩ <;> decide +kernel

private theorem rejected (c : Choice) (y : Row) (k t : Nat) (l : t<c.ticks) :
    ¬∀j : Fin 13,run (row c y k) t (-36+↑j.val)=Probe.marker.testBit j.val := by
  intro g
  have a := duration c
  apply noMatch c ⟨t,by omega⟩
  intro j
  have r := HiddenTile.Relay.evolve (prepared c y k) t (29+j.val-t) (by omega)
  rw [Ruler.frame,show -65+↑(29+j.val-t)+↑t= -36+↑j.val by omega] at r
  exact r.symm.trans (g j)

theorem land (c : Choice) (y : Row) (k : Nat) :
    Contact.Landed (row c y k) y (sent c k) c.ticks := by
  have r := normal c 7 (Contact.launch y) k
  refine ⟨?_,r.2,r.1⟩
  intro t l e
  exact rejected c y k t l (fun j => (Probe.fires _).mp e ⟨j.val,by omega⟩)

theorem flip (c : Choice) (y : Row) (k : Nat) :
    Contact.Landed (trial c y k) y (!(sent c k)) (c.ticks-5) := by
  have r := port c 7 (Contact.launch y) k true
  refine ⟨?_,r.2,r.1.trans ?_⟩
  · intro t l e
    have w := duration c
    apply rejected c y k (5+t) (by omega)
    intro j
    have q : run (row c y k) (5+t) (-36+↑j.val)=run (trial c y k) t (-36+↑j.val) := by
      rw [run_add]
      apply light_cone
      intro i _ u
      rw [trial,edited,if_neg (by omega)]
    rw [q]
    exact (Probe.fires _).mp e ⟨j.val,by omega⟩
  unfold sent
  cases c.bit k <;> cases c.accept <;> decide

end Rule30.Grid.Revisit.Visit.Three.Overflow.Station
