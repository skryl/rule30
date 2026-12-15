import Rule30.WatchHeadCanalBetweenResult
import Rule30.StationCapacity

/-! One uninterrupted pair of station clocks controls a triangle
extending arbitrarily far to the west. No intermediate station
or phase assumption occurs in the triangle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between

variable {x y : Row} {d : Int} {T p t i : Nat}

private theorem undo (t j : Nat) : ground t (j+2)=
    localRule (ground (t+1) (j+1)) (ground t (j+1)) (ground t j) := by
  rw [ground,back t (j+1)]
  rfl

private theorem invert (x : Row) (t : Nat) (b : Int) :
    run x t (b-1)=localRule (run x (t+1) b) (run x t b) (run x t (b+1)) := by
  rw [run,Rule30.step,localRule,localRule]
  cases run x t (b-1) <;> cases run x t b <;> cases run x t (b+1) <;> rfl

theorem Clocks.triangle (m : Clocks x d p T) (h : 77≤T) (l : 24≤t) (u : t≤T)
    (a : i+t≤41+T) : run x t (d-↑i)=ground (t+p) i := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    by_cases q : i≤41
    · exact m.settled h l u q
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    rw [show d-↑(j+2:Nat)=d-↑(j+1:Nat)-1 by omega,invert,
      show d-↑(j+1:Nat)+1=d-↑j by omega,undo,
      ih (j+1) (by omega) (t:=t+1) (by omega) (by omega) (by omega),
      ih (j+1) (by omega) l u (by omega),
      ih j (by omega) l u (by omega),show t+1+p=t+p+1 by omega]

/-- Even a deviation between widely separated stations is observable
at one of these two columns before its light cone passes both. -/
theorem disturbed (l : 24≤t) (q : run x t (d-↑i)≠ground (t+p) i) :
    ∃ s ≤ max 77 (t+(i-41)),
      run x s d ≠ clock (s+p) ∨ run x s (d-41) ≠ clock (s+p+1) := by
  apply Classical.byContradiction
  intro e
  have h : Clocks x d p (max 77 (t+(i-41))) := by
    intro s r
    exact ⟨Classical.byContradiction fun g => e ⟨s,r,Or.inl g⟩,
           Classical.byContradiction fun g => e ⟨s,r,Or.inr g⟩⟩
  exact q (h.triangle (by omega) l (by omega) (by omega))

theorem settledWest (u : ∀ s, run x s d=clock (s+p) ∧ run x s (d-41)=clock (s+p+1))
    (l : 24≤t) : Lower (run x t) d (t+p) := by
  intro i
  have m : Clocks x d p (77+i+t) := fun s _ => u s
  exact m.triangle (by omega) l (by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
