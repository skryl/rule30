import Rule30.CouplerStripeSelectBankVoteEastVisit

/-! A finite western test may alter the payload and
the following operands without altering the eastern input or
moving the current read. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

abbrev Patch (x y : Row) (k n : Nat) := Flow.Patch y x (Depth.slot k) n

variable {x y z : Row} {j n k s r : Nat} {a b : Bool}

theorem original (x : Row) (k : Nat) : Patch x x k 0 := fun _ _ => rfl

theorem agree (g : Patch x y k n) (f : Patch x z k r) : Shared (Depth.slot k+1) y z :=
  fun i l => (Flow.outside g i l).trans (Flow.outside f i l).symm

theorem kept (h : Seed x j) (u : Visit x s k a)
    (f : Shared (Depth.slot k+1) y x) : Link y s k a := by
  have e := u.size
  have z : Frame (right y s) := fun i l v =>
    (f.after s i (by unfold Depth.slot;omega)).trans (frame h u.tick i l v)
  exact linked (scan z e (Depth.sameGap u.gap (f.after s)))

theorem patchEdge (h : Seed x j) (g : Patch x y k n) : ∃i,Flow.Edge y i := by
  let i := Depth.slot k
  have e : i<0 := Flow.negative k
  have v : Flow.site i n+↑(-Flow.site i n).toNat=0 := by unfold Flow.site;omega
  apply Flow.boundedEdge (m:=Flow.site i n) (n:=(-Flow.site i n).toNat)
  · intro r l
    rw [g _ (Or.inl (Int.le_of_lt l)),blank h _ (by unfold Flow.site at l;omega)]
  rw [v,g _ (Or.inr e)]
  exact (edge h).1

theorem later (h : Seed x j) (u : Visit x s k a)
    (f : Patch x y k n) : ∃r b,Link y (s+s) r b := by
  have l := u.size
  have g := Flow.outside f
  have c : Clock x (s+s) := by simpa [Nat.mul_two] using multiple u.tick 2 (by decide)
  have w : Frame (right y (s+s)) := fun i e v =>
    (g.after _ i (by unfold Depth.slot;omega)).trans (frame h c i e v)
  obtain ⟨r,b,v,z⟩ := Pivot.deep (patchEdge h f)
    ((g _ (by unfold Depth.slot;omega)).trans (edge h).1) c.1
    (fun i l u => (w i l (by omega)).trans (Depth.origin _ _ u))
  exact ⟨r,b,linked (scan w v z)⟩

end Rule30.WriteChain.Select.Bank.Vote.East
