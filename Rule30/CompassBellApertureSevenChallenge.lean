import Rule30.CompassBellApertureSevenEndless

/-!
Diagnostic only. On a generating orbit that has not fired, flip
the veto bit during a request. This exchanges the two possible
outcomes of the following tick at the same detector.
-/
namespace Rule30.Watched.Control.Seven.Edge

theorem diagnostic {d : Nat} {y : Row} (h : Live d y) (g : d%7=6) (u : wants y=true) :
    (alarm.fires (step y) ↔ blocks y=false) ∧
    (alarm.fires (step (flip y 2)) ↔ blocks y=true) := by
  have a : Live d (flip y 2) := by
    constructor
    · intro i l;rw [flip,if_neg (by omega),h.stable _ l]
    have b := h.quiet
    rw [Watched.alarm_iff] at b ⊢
    simpa [flip] using b
  rw [nextAlarm h,nextAlarm a]
  unfold permit wants blocks at *
  simp [g,u,flip]

theorem intervene {n j : Nat} (h : 0<n) (l : j<10*n) :
    let y := run (stripe.row (payload n)) (7*j+6)
    (alarm.fires (step y) ↔ j+1=10*n) ∧
    (alarm.fires (step (flip y 2)) ↔ j+1<10*n) := by
  obtain ⟨a,b,_⟩ := arrives h
  have k : Live (7*j+6) (run (stripe.row (payload n)) (7*j+6)) := by
    rw [encoded] at a ⊢
    have e : ∀ i≤7*j+6, ¬alarm.fires (run (stripe.row (payload n)) i) := by
      rw [encoded];intro i v;exact a.2 _ (by omega)
    exact quiet _ _ (matchingSteps e)
  obtain ⟨u,v⟩ := b j l
  obtain ⟨r,t⟩ := diagnostic k (by omega) (by rw [wants,u];rfl)
  dsimp only
  rw [r,t,blocks,v]
  simp
  omega

theorem oneBit :
    stripe.row [true,false]=flip (wall 0) 3 ∧
    First (stripe.row [true,false]) 7 ∧
    Halts CTS.next target.marked (start [true,false]) := by
  constructor
  · rw [encoded]
    funext i
    by_cases l : i≤0
    · rw [(leading _).stable _ l,flip,if_neg (by omega)]
    by_cases g : 3<i
    · rw [flip,if_neg (by omega)]
      exact clear _ 0 i (by simp;omega)
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl <;> rfl
  apply accepted (d:=6)
  · intro i h
    rw [requested,permit,decide_eq_false (by omega : ¬i%7=6)]
    rfl
  decide +kernel

private theorem symbols (a : Nat → Scan.Token) (n : Nat) :
    (Scan.cells n a).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Scan.longer,List.length_append,ih];rfl

private theorem bits (xs : Scan.Tape) : xs.length≤(reader.encode xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [Tag.Table.encode,List.flatMap_cons,List.length_append,List.length_cons]
    rw [Tag.Table.encode] at ih
    have t : 0<(reader.token a).length := by simp [Tag.Table.token];omega
    omega

theorem enlarges (m : Nat) :
    ∃ n, m<n ∧ m<(iterateSource CTS.next (start []) n).tape.length := by
  obtain ⟨n,s,b,a,_⟩ := synchronized (w:=[]) (d:=m+1)
    (fun i _ u => endless.1 ⟨i,u⟩)
  refine ⟨n,by omega,?_⟩
  have g := a.arrive 0
  rw [Nat.add_zero] at g
  rw [g]
  apply Nat.lt_of_lt_of_le _ (bits (frame [] (m+1) s))
  simp only [frame,Scan.board,Scan.first,List.length_append,symbols,extent]
  omega

theorem program : target.prog.size=3384 ∧ target.mark.val=4 := by decide +kernel

end Rule30.Watched.Control.Seven.Edge
