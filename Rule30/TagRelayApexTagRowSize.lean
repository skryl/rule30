import Rule30.TagRelayApexTagLiteral

/-! Minimality for same-time contiguous forcing with arbitrary exteriors. The westernmost site is indispensable by left permutivity. Removing the easternmost site allows a continuation changing sample eight. -/
namespace Rule30.TagRelay.Apex.Tag.RowWord
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

open Diagonal.Packets.Spatial (cancel)

def Forces (x : Row) (b : Int) (w : Nat) :=
  ∀y : Row,(∀j,b≤j → j<b+↑w → y j=x j) →
    ∀r : Nat,r<11 → run y r sensor=(0x539:Nat).testBit r

variable {x : Row} {b : Int} {w : Nat}

theorem sufficient (g : detector.fires x) : Forces x (-894) 15 := by
  intro y e r l
  have h : detector.fires y := by
    rw [fires]
    intro j a
    rw [e _ (by omega) (by omega),((fires _).mp g) _ a]
  simpa only [Nat.zero_add] using forces (t:=0) (x:=y) h r l

theorem left (h : Forces x b w) : b≤ -894 := by
  apply Classical.byContradiction
  intro u
  let y : Row := fun j => if j= -894 then !x j else x j
  have a := h y (by intro j l _;exact if_neg (by omega)) 10 (by decide)
  have c := h x (fun _ _ _ => rfl) 10 (by decide)
  have m : y (-894)=x (-894) :=
    cancel (t:=10) (by intro j l _;exact if_neg (by omega)) (a.trans c.symm)
  simp [y] at m

theorem east (g : detector.fires x) (h : Forces x b w) : -880<b+↑w := by
  apply Classical.byContradiction
  intro u
  let y : Row := fun j => if j< -880 then x j else decide (j= -879)
  have a := h y (by intro j _ q;exact if_pos (by omega)) 8 (by decide)
  have m : Has y (-894) 19 0x866f := by
    intro i l
    have e : ∀k : Fin 19,(0x866f:Nat).testBit k.val=
        if (-894:Int)+↑k.val< -880 then (0x466f:Nat).testBit k.val
        else decide ((-894:Int)+↑k.val= -879) := by decide +kernel
    unfold y
    rw [e ⟨i,l⟩]
    split
    · exact (fires _).mp g _ (by omega)
    rfl
  have z := m.after 8 (m:=3) (by decide) 2 (by decide)
  have e : (evolve 0x866f 8).testBit 2=(0x539:Nat).testBit 8 := z.trans a
  exact (by decide +kernel : ¬(evolve 0x866f 8).testBit 2=(0x539:Nat).testBit 8) e

theorem minimal (g : detector.fires x) (h : Forces x b w) : 15≤w := by
  have := left h
  have := east g h
  omega

end Rule30.TagRelay.Apex.Tag.RowWord
