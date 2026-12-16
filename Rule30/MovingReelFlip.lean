import Rule30.MovingReelMatch

/-! A diagnostic change to just the single live storage cell.
All western control cells and every other site remain untouched. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq)

variable {p : Program} {x y : Row} {a b : Bool} {s : Register} {n m k : Nat}

theorem endTape.fixed (g : LeftEq x endTape) (t : Nat) : run x t (-948)=true := by
  have r (t : Nat) : ∀ i≤(-948:Int),run x t i=wall i := by
    induction t with
    | zero =>
      intro i l
      rw [run,g _ (by omega),endTape,if_pos l]
    | succ t ih => exact wall.next (by decide) ih
  exact r t _ (by decide)

theorem assemble.trace (g : LeftEq x (assemble p k m)) (u : s.placed x)
    (h : LeftEq y (assemble p k m)) (v : s.placed y) (t : Nat) :
    run x t (-948)=run y t (-948) := by
  induction m generalizing x y s k t with
  | zero => rw [endTape.fixed g,endTape.fixed h]
  | succ m ih =>
    have d : Prepared x (assemble p (k+1) m) s (p k) := ⟨g,u⟩
    have e : Prepared y (assemble p (k+1) m) s (p k) := ⟨h,v⟩
    by_cases l : t≤period
    · exact d.trace e l
    rw [show t=period+(t-period) by omega,run_add,run_add y]
    exact ih d.returns.1 d.returns.2 e.returns.1 e.returns.2 _

def flipLow (x : Row) : Row := fun i => if i=0 then !x i else x i

theorem flipLow.contact (g : (save a).placed x) : (save (!a)).placed (flipLow x) := by
  obtain ⟨u,v,w⟩ := Register.cells g
  have h := rawHolds (flipLow x)
  cases a <;> simp [flipLow,u,v,w,save,datum] at h <;> exact h

theorem flipLow.trace (a : Bool) (n k : Nat) (l : 0<k) (u : k≤release n) (t : Nat) :
    run (flipLow (contactRow a n k)) t (-948)=run (contactRow (!a) n k) t (-948) := by
  obtain ⟨g,e⟩ := contactRow.atTurn a n k (by unfold cutoff;omega)
  obtain ⟨h,r⟩ := contactRow.atTurn (!a) n k (by unfold cutoff;omega)
  rw [storedState.value _ _ _ l u] at e r
  apply assemble.trace _ (flipLow.contact e) h r
  intro i w
  rw [flipLow,if_neg (by omega),g _ w,remainder]

theorem contactRow.silent (a b : Bool) (n k t : Nat) (l : k<release n) (h : t≤period) :
    run (contactRow a n k) t (-948)=run (contactRow b n k) t (-948) := by
  have m : k<cutoff n := by unfold cutoff;omega
  apply (contactRow.ready a n k m).sameTrace (contactRow.ready b n k m) _ h
  rw [storedState.silent a n k l,storedState.silent b n k l]

theorem exampleSeed.silent (a b : Bool) (n t : Nat) (l : 103081≤t)
    (u : t<contactTime (release n)) :
    run (exampleSeed a n) t (-48520)=run (exampleSeed b n) t (-48520) := by
  let k := (t-103081)/period
  let r := (t-103081)%period
  have v := contactRow.silent a b n k r
    (by unfold k;unfold contactTime period at *;omega) (by unfold r period;omega)
  rw [contactRow,contactRow,←run_add,←run_add,station.sensor,station.sensor,
    show 103081+(period*k+r)=t by unfold k r period;omega] at v
  exact v

end Rule30.MovingReel
