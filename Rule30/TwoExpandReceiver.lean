import Rule30.TwoExpandArrival

/-! A stationary Rule 30 realization of just these sparse line
states would suffice for any two-counter source. The starting
pulse lies 4·2^X·3^Y cells to the left of the controller. -/
namespace Rule30.Two.Expand.Echo.Line
variable {Q : Type} {a : Q → Order Q} {s : State Q} {q : Q} {n t u : Nat}

variable {d : Detector}

theorem follow (h : Simulation (update a) (alarm a) d) {w : World Q} {x : Row}
    (u : h.Rel w x) (n : Nat)
    (b : ∀ i, i<n → ¬alarm a (iterateSource (update a) w i)) :
    ∃ t, n≤t ∧ h.Rel (iterateSource (update a) w n) (Rule30.run x t) ∧
      ∀ j, j<t → ¬d.fires (Rule30.run x j) := by
  induction n generalizing w x with
  | zero => exact ⟨0,Nat.le_refl _,u,fun _ e => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨t,lt,v,g⟩ := h.advance u (b 0 (by omega))
    obtain ⟨k,l,r,f⟩ := ih v (fun i e => b (i+1) (by omega))
    refine ⟨t+k,by omega,by rw [run_add];exact r,?_⟩
    intro i e
    by_cases p : i<t
    · exact g i p
    have z := f (i-t) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : t≤i)] at z

def receive (h : Simulation (update a) (alarm a) d) : Simulation (tick a) (done a) d where
  Rel s x := 0<s.2 ∧ (h.Rel (initial s) x ∨ ∃ z, h.Rel (arrival s z) x)
  finish := by
    rintro s x ⟨g,u|⟨z,u⟩⟩ b
    · exact (h.correct u).mp ((correct a s g).mp ⟨0,b⟩)
    exact h.finish u ((fires _ _ _ _ _).mpr ⟨rfl,b⟩)
  advance := by
    rintro s x ⟨g,u⟩ b
    have start : ∃ j z, h.Rel (arrival s z) (Rule30.run x j) ∧ ∀ i, i<j → ¬d.fires (Rule30.run x i) := by
      rcases u with u|⟨z,u⟩
      · obtain ⟨r,f⟩ := boot a s
        obtain ⟨k,_,v,e⟩ := follow h u _ f
        rw [r] at v
        exact ⟨k,_,v,e⟩
      exact ⟨0,z,u,fun i l => False.elim (by omega)⟩
    obtain ⟨j,z,v,e⟩ := start
    obtain ⟨k,t,r,f⟩ := follow h v _ (silent b g z)
    obtain ⟨w,l⟩ := restart b g z
    rw [l,←run_add] at r
    have pos : 0<duration a s := by unfold duration;omega
    refine ⟨j+k,by omega,⟨Nat.lt_trans g (growing a b g).2.2,Or.inr ⟨w,r⟩⟩,?_⟩
    intro i hi
    by_cases p : i<j
    · exact e i p
    have u := f (i-j) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : j≤i)] at u

def liftLine {p : Q → Instr Q} (h : Simulation (update (table p)) (alarm (table p)) d) :
    Realizes p d := lift (receive h)

theorem input {p : Q → Instr Q} (h : Simulation (update (table p)) (alarm (table p)) d)
    {c : Config Q} {x : Row} (u : h.Rel (initial (encode c 0)) x) :
    (liftLine h).Rel c x := ⟨0,positive _ _ _,Or.inl u⟩

end Rule30.Two.Expand.Echo.Line
