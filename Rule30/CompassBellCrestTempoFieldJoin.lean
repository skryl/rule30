import Rule30.CompassBellCrestTempoFieldExit

/-!
The finite installation duplicates the entire eastern half of the
period-67 orbit. Equality includes the pulse flanks at tick seven
and holds also for one-site interventions in the data.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit

def Same (x : Row) (j : Int) (z : Row) (p : Int) (lo : Int := 0) :=
  ∀i≥lo,x (j+i)=z (p+i)

def Pair (x : Row) (j : Int) (z : Row) (p : Int) :=
  West z p ∧ Same x j z p ∧ Strip x (j-9) 9 packet

variable {x y z : Row} {j p i k : Int}

theorem Same.tick (h : Same x j z p i) (t : Nat) :
    Same (run x t) j (run z t) p (i+↑t) := by
  induction t with
  | zero => simpa only [run,Int.natCast_zero,Int.add_zero] using h
  | succ t ih =>
    intro m l
    rw [run,run,step,step,Int.add_sub_assoc,Int.add_sub_assoc,
      Int.add_assoc,Int.add_assoc,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Same.change (h : Same x j z p i) (k : Int) :
    Same (Five.Stock.flip x (j+k)) j (Five.Stock.flip z (p+k)) p i := by
  intro u hu
  simp only [Five.Stock.flip,Int.add_right_inj,h _ hu]

theorem Pair.near (h : Pair x j z p) : Same x j z p (-9) := by
  intro u hu
  by_cases l : 0≤u
  · exact h.2.1 u l
  have a := (h.2.2 (u+9).toNat (by omega)).trans (h.1.last _ (by omega)).symm
  rwa [show j-9+↑(u+9).toNat=j+u by omega,show p-9+↑(u+9).toNat=p+u by omega] at a

theorem Pair.next (h : Pair x j z p) :
    Same (run x 8) (j-1) (run z 8) (p-1) := by
  intro u hu
  rw [show j-1+u=j+(u-1) by omega,show p-1+u=p+(u-1) by omega]
  exact h.near.tick 8 _ (by omega)

theorem Pair.low (h : Pair x j z p) : run x 8 (j-1)=false := by
  rw [←h.1.low]
  simpa only [Int.add_zero] using h.next 0 (by decide)

theorem Pair.atPulse (h : Pair x j z p) (v : Valid z p) :
    run x 7 (j-2)=true ∧ run x 7 j=true ∧ run x 7 (j-1)=(!run x 8 j) := by
  have e (i : Int) (l : i≤2) : run x 7 (j-i)=run z 7 (p-i) := by
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg]
    exact h.near.tick 7 _ (by omega)
  have a : run x 8 j=run z 8 p := by
    simpa only [Int.sub_add_cancel] using h.next 1 (by decide)
  rw [e 2 (by decide),e 1 (by decide),a,v.1.1.writes v.1.2,v.pulse]
  have g := e 0 (by decide)
  rw [Int.sub_zero,Int.sub_zero] at g
  rw [g]
  exact ⟨v.flanks.1,v.flanks.2,rfl⟩

theorem Pair.use (h : Pair x j z p) (k : Int) : uses x j k ↔ uses z p k := by
  have a := h.near.tick 8 0 (by decide)
  have b := (h.near.change k).tick 8 0 (by decide)
  rw [Int.add_zero,Int.add_zero] at a b
  rw [uses,uses,a,b]

theorem Pair.control (h : Pair x j z p) (v : Run z p) :
    Pair (Five.Stock.flip x (j+1)) j (Five.Stock.flip z (p+1)) p := by
  refine ⟨v.edit.1,h.2.1.change 1,?_⟩
  intro u hu
  rw [Five.Stock.flip,if_neg (by omega),h.2.2 _ hu]

theorem Pair.dispatch (h : Pair x j z p) (v : Run z p) :
    different x (Five.Stock.flip x (j+1)) j := by
  rw [different,h.use,h.use,h.use,(h.control v).use,(h.control v).use,(h.control v).use]
  exact v.dispatch

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
