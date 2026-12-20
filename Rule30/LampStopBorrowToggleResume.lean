import Rule30.LampStopBorrowToggleRead

/-!
Enter the physical program at any record boundary with an arbitrary
eastern continuation. The carry window agrees with the original
orbit on every tick. Even where the full READ detector can see the
new continuation, its central sites force a record boundary.
-/
namespace Rule30.LampStop.Borrow.Toggle.Resume
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 1400000

def At (x : Row) (f : Program) (s : Bool) (n : Nat) :=
  Fits x (face (record f s n) (stock (tape f) n))

variable {x : Row} {f : Program} {s : Bool} {n : Nat}

theorem enter (h : Fits x (face (pulse true s 1) (stock (tape f) 2)))
    (a : f 0=true) : At x f s 2 := by
  rw [At,show record f s 2=pulse (f 0) s 1 from Watch.next_record f s 0 1,a]
  exact h

theorem next (h : At x f s n) (k : Nat) : At (run x (24*k)) f s (n+k) := by
  induction k with
  | zero => simpa [Rule30.run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact step (fun i l => (ih i l).trans ((aligned f s).join (n+k) i l)) (legal f s _)

theorem read (h : At x f s n) (k : Nat) :
    Strip (run x (24*k)) (-23) 24 (record f s (n+k)).bits := by
  intro i l
  rw [next h k _ (by omega)]
  exact face_sites _ _ _ l

theorem compare (h : At x f s n) (k : Nat) :
    Fits (run x (24*k)) (run (board f s) (24*n+24*k)) := by
  have u : Fits (board f s) (board f s) := fun _ _ => rfl
  rw [←Nat.mul_add]
  intro i l
  rw [next h k _ l,execute u _ _ l]

theorem register (h : At x f s n) (t k : Nat) (l : 24*n+t=96*k) :
    run x t (-19)=value f s k := by
  have u : Fits (board f s) (board f s) := fun _ _ => rfl
  have q := compare h (t/24) (-19) (by decide)
  rw [show 24*(t/24)=t by omega,l,Toggle.register u] at q
  exact q

theorem seven (h : At x f s n) (t j : Nat) (l : j<7) :
    run x t (-19+↑j)=run (board f s) (24*n+t) (-19+↑j) := by
  have u : Fits (board f s) (board f s) := fun _ _ => rfl
  let k := t/24
  let r := t%24
  have w : t=24*k+r := by unfold k r;omega
  have z : r<24 := by unfold r;omega
  have a : Strip (run (run x (24*k)) 24) (-23) 24 (record f s (n+k+1)).bits := by
    rw [←run_add,←Nat.mul_succ,show n+k+1=n+(k+1) by omega]
    exact read h _
  have b : Strip (run (run (board f s) (24*(n+k))) 24) (-23) 24
      (record f s (n+k+1)).bits := by
    rw [←run_add,←Nat.mul_succ]
    exact Toggle.read u _
  rw [w,show 24*n+(24*k+r)=24*(n+k)+r by omega,run_add,run_add (board f s),
    Watch.read (legal f s _) (read h k) a z l,
    Watch.read (legal f s _) (Toggle.read u _) b z l]

theorem watch (h : At x f s n) (t : Nat) :
    Watch.detector.fires (run x t) ↔
    (24*n+t)%96=24 ∧ value f s ((24*n+t)/96)=true ∧ f ((24*n+t)/96)=true := by
  have u : Fits (board f s) (board f s) := fun _ _ => rfl
  rw [←Watch.exact_time u]
  apply forall_congr'
  intro i
  exact iff_of_eq (congrArg (fun z => z=Watch.detector.pattern.get i) (seven h t i.val i.isLt))

theorem probe (h : At x f s n) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃k,24*n+t=96*(k+1) ∧ value f s k=true ∧ f k=true ∧ f (k+1)=true := by
  have u : Fits (board f s) (board f s) := fun _ _ => rfl
  rw [←Probe.match_time u]
  have a (p : 24*n+t=96*((24*n+t)/96)) :
      Probe.detector.fires (run x t) ↔ Probe.detector.fires (run (board f s) (24*n+t)) := by
    have q := compare h (t/24)
    rw [show 24*(t/24)=t by omega] at q
    rw [Probe.fires,Probe.fires]
    apply forall_congr'
    intro i
    rw [q _ (by omega)]
  constructor
  · intro e
    have z : Probe.Center (run (board f s) (24*n+t)) := by
      intro i
      rw [←seven h t i.val i.isLt]
      exact Probe.center e i
    exact (a (Probe.center_time u _ z)).mp e
  exact fun e => (a (Probe.on_time u _ e)).mpr e

end Rule30.LampStop.Borrow.Toggle.Resume
