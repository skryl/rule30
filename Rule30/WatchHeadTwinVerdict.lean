import Rule30.WatchHeadTwinInstall

/-! A fixed alarm for two independently addressed bits. No branch
can be marked until both original symbols of its terminal Queue
have been consumed. All three positive branches first mark a new
one, and changing that write alone prevents the stationary alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin

theorem early (p : Key) (t : Nat) (h : t<4*endStep p) :
    ¬alarm.fires (run (start p) t) := by
  cases e : yes p
  · exact fun f => quiet p e ⟨_,f⟩
  exact (terminal p e).2 _ (Nat.lt_trans h (launchMark p).2)

theorem timing (p : Key) : 0<4*firstStep p ∧ 4*firstStep p<4*endStep p := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide

theorem empty (p : Key) (h : yes p=false) :
    CTS.halted (CTS.next (CTS.next (source p))) := by
  rw [CTS.halted,(produced p).1]
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> first | contradiction | rfl

private theorem afterQuiet {x : Row} (h : ¬alarm.eventually x) (d : Nat) :
    ¬alarm.eventually (run x d) := by
  rintro ⟨j,f⟩
  exact h ⟨d+j,by rw [run_add];exact f⟩

def simulation : Simulation (@CTS.next prog) goal.marked alarm where
  Rel c x := (∃ k p, c=state k p ∧ x=past k p) ∨
    (∃ p, c=CTS.next (source p) ∧ x=run (start p) (4*firstStep p)) ∨
    (∃ p, c=CTS.next (CTS.next (source p)) ∧ x=run (start p) (4*endStep p)) ∨
    (CTS.halted c ∧ ¬alarm.eventually x)
  finish := by
    rintro c x (⟨k,p,rfl,rfl⟩|⟨p,rfl,rfl⟩|⟨p,rfl,rfl⟩|⟨h,_⟩) m
    · cases k with
      | zero => exact False.elim ((clean p).1 m)
      | succ k => exact False.elim ((moves k p).1 m)
    · exact False.elim ((clean p).2 m)
    · refine ⟨stamp p-4*endStep p,?_⟩
      rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (launchMark p).2)]
      exact (terminal p ((produced p).2.mp m)).1
    have f := m.2
    rw [show c.tape=[] from h] at f
    contradiction
  advance := by
    rintro c x (⟨k,p,rfl,rfl⟩|⟨p,rfl,rfl⟩|⟨p,rfl,rfl⟩|⟨h,g⟩) m
    · cases k with
      | zero =>
        exact ⟨_,(timing p).1,.inr (.inl ⟨p,rfl,rfl⟩),
          fun j l => early _ _ (Nat.lt_trans l (timing p).2)⟩
      | succ k =>
        exact ⟨2,by decide,.inl ⟨k,p,(moves k p).2,
          remaining (u:=1) (show k+1=1+k by omega) p⟩,
          fun j l => silentBefore _ _ _ (by omega)⟩
    · have l := (timing p).2
      refine ⟨4*endStep p-4*firstStep p,by omega,.inr (.inr (.inl ⟨p,rfl,?_⟩)),?_⟩
      · rw [←run_add,Nat.add_sub_of_le (by omega)]
      intro j r
      rw [←run_add]
      exact early _ _ (by omega)
    · have h := Bool.eq_false_iff.mpr (mt (produced p).2.mpr m)
      have q := empty p h
      have e : CTS.next (CTS.next (CTS.next (source p)))=CTS.next (CTS.next (source p)) := by
        rw [CTS.next,show (CTS.next (CTS.next (source p))).tape=[] from q]
      have u := afterQuiet (quiet p h) (4*endStep p)
      exact ⟨1,by decide,.inr (.inr (.inr ⟨by rwa [e],afterQuiet u 1⟩)),fun j _ z => u ⟨j,z⟩⟩
    have e : CTS.next c=c := by rw [CTS.next,show c.tape=[] from h]
    exact ⟨1,by decide,.inr (.inr (.inr ⟨by rwa [e],afterQuiet g 1⟩)),fun j _ z => g ⟨j,z⟩⟩

theorem exact (n : Nat) (p : Key) :
    alarm.eventually (code.row (tape n p)) ↔
    Halts CTS.next goal.marked (CTS.initial prog (tape n p)) :=
  (simulation.correct (.inl ⟨5*n,p,(ready n p).symm,installation n p⟩)).symm

theorem hit (n : Nat) (p : Key) (h : yes p=true) :
    FirstHit (code.row (tape n p)) (10*n+stamp p) := by
  refine ⟨by rw [run_add,atLaunch];exact (terminal p h).1,?_⟩
  intro t l
  by_cases u : t<10*n
  · rw [installation]
    exact silentBefore _ _ _ (by omega)
  rw [show t=10*n+(t-10*n) by omega,run_add,atLaunch]
  exact (terminal p h).2 _ (by omega)

theorem reject (n : Nat) : ¬alarm.eventually (code.row (tape n (false,false))) := by
  rintro ⟨t,f⟩
  by_cases u : t<10*n
  · rw [installation] at f
    exact silentBefore _ _ _ (by omega) f
  rw [show t=10*n+(t-10*n) by omega,run_add,atLaunch] at f
  exact quiet (false,false) rfl ⟨_,f⟩

theorem truth (n : Nat) (a b : Bool) :
    alarm.eventually (code.row (tape n (a,b))) ↔ a=true ∨ b=true := by
  constructor
  · intro h
    cases a <;> cases b <;> first | decide | exact False.elim (reject n h)
  exact fun h => ⟨_,(hit n (a,b) (by simpa [yes] using h)).1⟩

theorem transmitted (n : Nat) (p : Key) (h : yes p=true) :
    let x := run (code.row (tape n p)) (10*n+write p)
    x (48+↑(write p))=true ∧
    ∀ b, alarm.eventually (trial x (48+↑(write p)) b) ↔ b=true := by
  dsimp only
  rw [run_add,atLaunch]
  exact ⟨(firstWrite p h).2.2.2,diagnostic p h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
