import Rule30.QuickStopTripwirePulseDock

/-! The remaining commands expose the selected word and the first
empty tape. The small detector at sites 7 through 11 hits one
command later. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

def Finish (x : Row) (s : Slot) :=
  state (pins x)=.one ∧ select (pins x)=s ∧
    Displays (row x 1) s ∧ Displays (row x (countdown s)) .vacant ∧
    (s=.zero ∨ (s=.ten ∧ Displays (row x 2) .zero)) ∧
    First (trial x) (countdown s+1)

def Plan (x : Row) (k : Nat) (s : Slot) :=
  k≤1 ∧ Finish (run x (22*k)) s ∧
    (k=1 → state (pins x)=.one ∧ select (pins x)=.eleven ∧
      state (pins (run x 11))=.eleven) ∧
    First (trial x) (2*k+countdown s+1)

variable {x : Row} {s : Slot} {k : Nat}

theorem straight (a : state (pins x)=.one) (w : hit x=false) (c : select (pins x)=s)
    (g : s=.zero ∨ s=.ten) (d : Displays (run x 11) s) : Finish x s := by
  refine ⟨a,c,d,?_⟩
  rcases g with rfl|rfl
  · have e : Displays (row x 2) .vacant := by
      rw [row_next x 1]
      exact d.next (by simp [advance])
    refine ⟨e,Or.inl rfl,ends e,fun i l => ?_⟩
    change i<3 at l
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact w
    · exact d.1.wait
    exact e.1.wait
  have e : Displays (row x 2) .zero := by
    rw [row_next x 1]
    exact d.next (by simp [advance])
  have f : Displays (row x 3) .vacant := by
    rw [row_next x 2]
    exact e.next (by simp [advance])
  refine ⟨f,Or.inr ⟨rfl,e⟩,ends f,fun i l => ?_⟩
  change i<4 at l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact w
  · exact d.1.wait
  · exact e.1.wait
  exact f.1.wait

theorem Departure.plan (h : Departure x) : ∃k s, Plan x k s := by
  obtain ⟨_,r,a,⟨c,d⟩|⟨c,d⟩|⟨c,d,u,p,g⟩⟩ := h
  · have m := straight a r c (Or.inl rfl) d
    exact ⟨0,.zero,by decide,m,fun e => by contradiction,m.2.2.2.2.2⟩
  · have m := straight a r c (Or.inr rfl) d
    exact ⟨0,.ten,by decide,m,fun e => by contradiction,m.2.2.2.2.2⟩
  have f : advance .one (pins (run x 22))≠.alarm := by
    rw [advance]
    rcases g with l|l <;> rw [l] <;> decide
  have m := straight p.2 p.1.wait rfl g (p.next f)
  have i := m.2.2.2.2.2
  have e (j : Nat) : trial x (2+j)=trial (run x 22) j := by
    rw [trial,trial,show 11*(2+j)=22+11*j by omega,run_add]
  refine ⟨1,_,by decide,m,fun _ => ⟨a,c,d⟩,?_,?_⟩
  · rw [show 2*1=2 by decide,Nat.add_assoc,e];exact i.1
  intro j l
  rcases (show j=0 ∨ j=1 ∨ 2≤j by omega) with rfl|rfl|v
  · exact r
  · exact u
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [e]
  exact i.2 _ (by omega)

def delay (k : Nat) (s : Slot) := 22 + (11*(2*k+countdown s+1)+10)

theorem Plan.delays (h : Plan x k s) :
    delay k s=65 ∨ delay k s=76 ∨ delay k s=87 ∨ delay k s=98 := by
  have l := h.1
  unfold delay countdown
  split <;> omega

end Rule30.Quick.Stop.Free.Tripwire.Pulse
