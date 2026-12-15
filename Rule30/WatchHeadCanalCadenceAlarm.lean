import Rule30.WatchHeadCanalCadenceInput

/-! Generated first marks after arbitrarily many busy commands.
All eight inputs share the same receiver and deadline for each
length. The local classification remains early. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence

variable (k : Nat) (a b c : Bool)

def clock (k : Nat) (a b c : Bool) := sender (span k) k a b c

theorem exact :
    Watched.alarm.eventually (code.row (tape k a b c)) ↔
    Halts CTS.next goal.marked (source k a b c) := by
  rw [placed,Triple.decision]
  exact (sourceVerdict k a b c).symm

theorem reports :
    Watched.alarm.eventually (code.row (tape k a b c)) ↔
      ∃ m, (clock k a b c).RawReport (Fast.shape prog) 6 m 0 :=
  (exact k a b c).trans ((clock k a b c).rawObserver (p:=goal) (loaded _ _ _ _ _) rfl)

theorem first (q : yes a c) :
    Watched.Control.First (code.row (tape k a b c)) (deadline k) := by
  rw [placed]
  exact fires (Triple.first _ a b c q _).1

theorem off (i : Nat) :
    ¬Watched.alarm.fires (run (code.row (tape k false b false)) i) :=
  fun g => never k b ((exact k false b false).mp ⟨i,g⟩)

theorem firstMark (q : yes a c) :
    let x := clock k a b c
    Watched.Control.First x.x (deadline k) ∧
    ∃ u d, Path x 0 (turn k a b) u ∧
      x.Mark 7 6 (x.row u) ∧ x.RawMove (Fast.shape prog) (x.row u) d ∧
      x.P*u<deadline k ∧ deadline k<x.P*(u+d) ∧
      ∀ i<turn k a b, ∃ m e, 0<e ∧ m+e≤u ∧
        x.State (iterateSource CTS.next (source k a b c) i) m ∧
        x.RawMove (Fast.shape prog) (x.row m) e ∧ ¬x.Mark 7 6 (x.row m) := by
  intro x
  obtain ⟨u,p⟩ := live (span k) k a b c
  obtain ⟨g,h,d,z,r,_⟩ := interval k a b c q p
  exact ⟨fires (Triple.first _ a b c q _).1,u,d,p,g,z,h,r,
    fun i l => earlierMoves _ _ _ _ _ p l⟩

theorem unbounded :
    6+7*k≤turn k a b ∧ k≤writes k a b c ∧
    tally (source k a b c) (turn k a b)=writes k a b c := by
  exact ⟨by unfold turn size;omega,by unfold writes;omega,(history k a b c).2.2⟩

theorem busyNegative (r : Nat) :
    let x := clock (k+1) false b false
    (∃ u, Path x 0 (size (k+1)+7*r) u) ∧
    tally (source (k+1) false b false) (size (k+1)+7*r)=k+1+b.toNat+r ∧
    (∀ i, ¬CTS.halted (iterateSource CTS.next (source (k+1) false b false) i)) ∧
    (∀ t, ¬Watched.alarm.fires (run x.x t)) :=
  ⟨busy _ _ _ _,(activeForever k b r).2.2,fun i => (endless _ b (by omega) i).1,
    fun t => by have e := off (k+1) b t;rw [placed] at e;exact e⟩

theorem localBefore (q : yes a c) {u : Nat} (p : Path (clock k a b c) 0 (turn k a b) u) :
    First (clock k a b c).x (site (span k)) 180 ∧ 180<32*u := by
  have e := (Triple.first (span k) a b c q 0).1
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at e
  refine ⟨e,?_⟩
  have l (s : CTS.Config prog) (j m : Nat) (x : Fast.Clock)
      (v : x.Loaded prog) (h : Path x j m u) (r : x.State s j) : j+m≤u := by
    clear p
    induction h generalizing s with
    | ready => omega
    | step a _ ih =>
      obtain ⟨d,g⟩ := (x.rawTransition v r).2 _ a
      have := ih (CTS.next s) g
      omega
  have z := l (source k a b c) 0 (turn k a b) (clock k a b c) (loaded _ _ _ _ _) p
    ((clock k a b c).start rfl)
  have := unbounded k a b c
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
