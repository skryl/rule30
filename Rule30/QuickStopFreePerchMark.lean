import Rule30.QuickStopFreePerchClock

/-! A fixed temporal test checked on every block of 100 rows.
No strobe is supplied to the test. It observes sites 3 and 24–27.
The final row is in the permanently quiet set. -/
namespace Rule30.Quick.Stop.Free.Port.Perch

def Mark (x : Row) (t : Nat) :=
  Clock x t ∧ ∀ j<4,stripe (run x (t+33+22*j))

variable {x : Row} {t u k : Nat}

theorem Mark.sound (a : Primed x) (m : Mark x t) :
    t%11=0 ∧ Neutral (run x (t+99)) ∧ operand (run x (t+99))=42 ∧
      (∀ r,run x r 3=idle r) ∧ ∀ i,issued x i=false := by
  have h := m.1.sync a
  have e (j : Nat) (l : j<4) : stripe (run x (11*(t/11+2+1+2*j))) := by
    rw [show 11*(t/11+2+1+2*j)=t+33+22*j by omega]
    exact m.2 j l
  have y := all_four a (k:=t/11+2) (by omega) h.2 e
  have p := capture a y.1 y.2
  have c := y.2 3 (by decide)
  rw [show 11*(t/11+2+7)=t+99 by omega] at p
  rw [show 11*(t/11+2+1+2*3)=t+99 by omega] at c
  exact ⟨h.1,p,c,quiet a y.1 y.2⟩

private theorem toggle (a : Neutral x) (j : Nat) :
    operand (run x (11*j))=if j%2=0 then operand x else 121-operand x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,run_add,(a.returned j).toggle.2,ih]
    have v := a.toggle.1
    split <;> split <;> omega

theorem Mark.later (a : Primed x) (m : Mark x t) (l : t≤u) :
    Mark x u ↔ (u-t)%22=0 := by
  obtain ⟨v,n,q,s,_⟩ := m.sound a
  constructor
  · intro g
    obtain ⟨r,_,w,_⟩ := g.sound a
    have h := toggle n ((u-t)/11)
    rw [←run_add,show t+99+11*((u-t)/11)=u+99 by omega,w,q] at h
    split at h <;> omega
  intro e
  constructor
  · intro j _
    rw [s,idle,idle,show (u+j)%11=j%11 by omega]
  intro j b
  by_cases c : u+33+22*j<t+99
  · rw [show u+33+22*j=t+33+22*((u-t)/22+j) by omega]
    exact m.2 _ (by omega)
  apply stripe_of
  let d := (u-t)/22+j-3
  have y := toggle n (2*d)
  rw [←run_add,q,if_pos (by omega)] at y
  rw [show u+33+22*j=t+99+11*(2*d) by unfold d;omega]
  exact y

theorem occurs (h : Neutral (run x (11*k))) :
    Mark x (11*k) ∨ Mark x (11*k+11) := by
  have w (v : Nat) (q : v≤1) (j : Nat) :
      run x (11*k+11*v+j) 3=idle j := by
    rw [Nat.add_assoc,run_add,h.running.1,idle,idle,show (11*v+j)%11=j%11 by omega]
  have next (v : Nat) (q : v≤1)
      (p : operand (run x (11*k))=if v=0 then 79 else 42) :
      Mark x (11*k+11*v) := by
    refine ⟨fun j _ => w v q j,?_⟩
    intro j _
    apply stripe_of
    have b := toggle h (v+3+2*j)
    rw [←run_add,p] at b
    rw [show 11*k+11*v+33+22*j=11*k+11*(v+3+2*j) by omega]
    split at b <;> split at b <;> omega
  rcases h.toggle.1 with q|q
  · exact Or.inr (next 1 (by decide) q)
  exact Or.inl (next 0 (by decide) q)

theorem exact (a : Primed x) :
    (∃ t, Mark x t) ↔ ∃ k, Neutral (run x (11*k)) := by
  constructor
  · rintro ⟨t,m⟩
    have q := m.sound a
    exact ⟨t/11+9,by rw [show 11*(t/11+9)=t+99 by omega];exact q.2.1⟩
  rintro ⟨k,h⟩
  rcases occurs h with b|b <;> exact ⟨_,b⟩

end Rule30.Quick.Stop.Free.Port.Perch
