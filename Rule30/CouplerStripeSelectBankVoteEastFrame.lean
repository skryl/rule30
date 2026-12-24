import Rule30.CouplerStripeSelectBankVoteEastClock

/-! The launch region remains finite. The comparison
row used for the proof agrees through site 31 and thus all
left-running rays needed by the scan. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Frame (y : Row) := ∀i : Int,-14≤i → i≤31 → y i=Depth.base true i

def trim (y : Row) : Row := fun i => if i≤31 then y i else Depth.base true i

variable {x y : Row} {j s k : Nat} {a : Bool}

theorem frame (h : Seed x j) (c : Clock x s) : Frame (right x s) :=
  fun i l u => (c.2.2 i l).trans (h.west _ u)

theorem tag (h : Frame y) : Depth.Launch y := by
  have z := (Depth.launches true 0).mpr rfl
  rw [Switch.Register.start,Depth.spelling] at z
  rw [Depth.spelling]
  exact fun i l => (h _ (by omega) (by omega)).trans (z i l)

theorem restored (h : Frame y) : Shared (-14) (trim y) (Depth.base true) := by
  intro i l
  unfold trim
  split
  · exact h i l (by omega)
  rfl

theorem rays (y : Row) : Carrier.Agree 31 y (trim y) :=
  fun i l => by rw [trim,if_pos l]

theorem matchAt (y : Row) (s : Nat) (i : Int) (h : i+2*↑s≤31) :
    right y s i=right (trim y) s i := by
  rw [Switch.Register.west,Switch.Register.west]
  exact (rays y).after s _ h

theorem compare (h : Frame y) (l : 8≤k) (g : Depth.Gap y k a) :
    Depth.Scan (trim y) true k a := by
  have f := restored h
  have z (i : Int) (e : -14≤i) (u : i<0) := (f i e).trans (Depth.origin _ _ u)
  have st : Pivot.State (trim y) false false :=
    ⟨fun _ _ => f _ (by omega),z _ (by decide) (by decide),z _ (by decide) (by decide)⟩
  have u := Depth.nearSpot k a
  refine Triple.depth (Pivot.ready st) ⟨g.size,?_,?_,fun b => False.elim (by omega)⟩
  · rw [←rays y _ (by omega),g.mark]
  intro i b v
  rw [←rays y _ (by omega),g.clear _ b v]

end Rule30.WriteChain.Select.Bank.Vote.East
