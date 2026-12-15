import Rule30.CompassBellBatchRound

/-!
The test stream contains every digit plane. Its construction never
checks whether the two fields agree, and never truncates at a hit.
Once every count has shrunk to zero, the actual tag tape circulates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

def Small (d : Nat) (ps : Counts) := ∀ p∈ps, p.1<2^d ∧ p.2<2^d
def Equal (ps : Counts) := ∀ p∈ps, p.1=p.2

def rounds : Nat → Counts → List Xor.Pair
  | 0, _ => []
  | d+1, ps => scan ps ++ rounds d (ps.map half)

def Matches (c : State) (xs : List Xor.Pair) : Prop :=
  (Xor.Quiet xs ∧ ¬Reaches c) ∨ ∃ j, Hit xs j ∧ FirstMark c j

theorem Matches.prepend {c d : State} {xs ys : List Xor.Pair}
    (m : Matches d ys) (q : Xor.Quiet xs) (r : Clear c (Xor.duration xs) d) :
    Matches c (xs++ys) := by
  rcases m with ⟨h,a⟩|⟨j,u,b⟩
  · exact .inl ⟨(Xor.quiet_append ..).mpr ⟨q,h⟩,mt r.continue.mp a⟩
  exact .inr ⟨_,u.later _ q,r.transfer b⟩

theorem shrink {d : Nat} {ps : Counts} (h : Small (d+1) ps) :
    Small d (ps.map half) := by
  intro x u
  obtain ⟨⟨m,n⟩,v,rfl⟩ := List.mem_map.mp u
  have a : m<2^d*2 ∧ n<2^d*2 := by rw [←Nat.pow_succ];exact h _ v
  change m/2<2^d ∧ n/2<2^d
  omega

theorem exhausted {ps : Counts} (h : Small 0 ps) : ¬Reaches (start (queues ps)) := by
  have z : ∀ p∈ps, p.1=0 ∧ p.2=0 := by simpa [Small] using h
  have q : Xor.Quiet (scan ps) := by
    rw [scan_quiet]
    intro p m
    rw [(z p m).1,(z p m).2]
  have e : ps.map half=ps := by
    conv => rhs; rw [←List.map_id ps]
    apply List.map_congr_left
    rintro ⟨a,b⟩ h'
    obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := z _ h'
    rfl
  have g := (requeue ps q).whole
  rw [e] at g
  cases ps with
  | nil =>
    have c : Clear (start []) 1 (start []) :=
      .step (fun w => (by decide : (0:Fin 6)≠2) w.1) (.done _)
    exact c.cycle (by decide)
  | cons p ps =>
    obtain ⟨a,b⟩ := p
    apply g.cycle
    rw [queues,List.length_append,length,span]
    omega

theorem valid (d : Nat) (ps : Counts) : Xor.Valid (rounds d ps) := by
  induction d generalizing ps with
  | zero => simp [rounds,Xor.Valid]
  | succ d ih => exact (Xor.valid_append ..).mpr ⟨scan_valid ps,ih _⟩

theorem quiet (d : Nat) (ps : Counts) (h : Small d ps) :
    Xor.Quiet (rounds d ps) ↔ Equal ps := by
  induction d generalizing ps with
  | zero =>
    have z : ∀ p∈ps, p.1=0 ∧ p.2=0 := by simpa [Small] using h
    exact iff_of_true (by simp [rounds,Xor.Quiet]) (fun p m => (z p m).1.trans (z p m).2.symm)
  | succ d ih =>
    rw [rounds,Xor.quiet_append,scan_quiet,ih _ (shrink h)]
    constructor
    · rintro ⟨r,b⟩ p m
      have a := r p m
      have e : p.1/2=p.2/2 := b _ (List.mem_map.mpr ⟨p,m,rfl⟩)
      omega
    intro e
    refine ⟨fun p m => by rw [e p m],?_⟩
    intro u m
    obtain ⟨p,w,rfl⟩ := List.mem_map.mp m
    change p.1/2=p.2/2
    rw [e p w]

theorem match_rounds (d : Nat) (ps : Counts) (h : Small d ps) :
    Matches (start (queues ps)) (rounds d ps) := by
  induction d generalizing ps with
  | zero => exact .inl ⟨by simp [rounds,Xor.Quiet],exhausted h⟩
  | succ d ih =>
    rw [rounds]
    by_cases q : Xor.Quiet (scan ps)
    · apply (ih _ (shrink h)).prepend q
      rw [scan_size]
      exact (requeue ps q).whole
    obtain ⟨j,u,b⟩ := fail ps q
    exact .inr ⟨j,u.before _,by simpa only [List.append_nil] using b []⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
