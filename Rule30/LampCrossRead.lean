import Rule30.LampCrossArchive

/-!
One calibrated cell per transaction. Knowing the starting row of
that transaction and the number of later blocks determines the
cell and calibration. Neither depends on later choices.
-/
namespace Rule30.Quick.LampCross
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

/-- The 560-cell bands for different transactions are disjoint. -/
def address (x n : Nat) : Int := 567-(arrivalTick x:Int)+560*n

def reference (x n : Nat) : Bool :=
  run (row x) (560*(n+1)) (address x n)

/-- Calibrate against the unedited row over the same duration. -/
def decode (x n : Nat) (v : Row) : Bool :=
  polarity x ^^ reference x n ^^ v (address x n)

variable {x y : Nat} {j : Int} {s t : List Bool}

theorem band (h : Ready x) (n : Nat) :
    33+560*(n:Int)≤address x n ∧ address x n≤557+560*(n:Int) := by
  have p := within h
  unfold address
  omega

theorem separate (h : Ready x) (k : Ready y) {m n : Nat} (l : m<n) :
    address x m<address y n := by
  have a := band h m
  have b := band k n
  omega

/-- Later switches all lie west of the advancing cutoff. All
the bits on and east of that cutoff follow unedited Rule 30. -/
theorem unaffected (h : Ready x) (l : 7<j) (s : List Bool) :
    ∀ i≥j+560*(s.length:Int),
      row (replay x s) i=run (row x) (560*s.length) i := by
  induction s generalizing x j with
  | nil => exact fun _ _ => rfl
  | cons a s ih =>
    intro i r
    have m : i≥j+560+560*(s.length:Int) := by rw [List.length_cons] at r;omega
    rw [replay,ih (stays h a) (j:=j+560) (by omega) i m]
    have p := beyond (far h a l) (560*s.length) i (by omega)
    rw [p,←run_add,List.length_cons,show 560+560*s.length=560*(s.length+1) by omega]

private theorem opposite {u v : Bool} (p : u≠v) : u=(v ^^ true) := by
  cases u <;> cases v <;> simp_all

theorem recordedBit (h : Ready x) (b : Bool) (s : List Bool) :
    row (replay x (b::s)) (address x s.length)=(reference x s.length ^^ b) := by
  have k := band h s.length
  have w : 7<567-(arrivalTick x:Int) := by
    have g := within h
    omega
  have eq := unaffected (stays h b) w s (address x s.length) (by unfold address;omega)
  rw [replay,eq,reference]
  cases b
  · rw [Bool.xor_false,untouched h,←run_add,
      show 560+560*s.length=560*(s.length+1) by omega]
  have a := (recorded h (show true≠false by decide)).2.2
  have f := (moves a (560*s.length)).1
  rw [show 567-(arrivalTick x:Int)+↑(560*s.length)=address x s.length by
      unfold address;omega,untouched h,←run_add,
    show 560+560*s.length=560*(s.length+1) by omega] at f
  exact opposite f

/-- The same bit that sets the low detector remains readable,
despite any subsequent comparison history of the given length. -/
theorem decision (h : Ready x) (b : Bool) (s : List Bool) :
    let v := evaluate (row (base x)) (time x) false b
    let z := decode x s.length (row (replay x (b::s)))
    (alarm.fires (run v 8) ↔ z=true) ∧
    (Pace.clocked.fires (run v 10) ↔ z=false) ∧ (z=true → Pace.clocked.fires (run v 18)) := by
  have a := (resume h b).2.2
  have p : decode x s.length (row (replay x (b::s)))=(polarity x ^^ b) := by
    rw [decode,recordedBit h]
    exact (show ∀ i j k : Bool, (i ^^ j ^^ (j ^^ k))=(i ^^ k) by decide) _ _ _
  dsimp only
  rw [p]
  exact ⟨a.alarm,a.early.trans (by simp),a.delay⟩

/-- A linear interval of the final physical row separates all
equal-length switch histories. -/
theorem capacity (h : Ready x) (r : s.length=t.length)
    (p : ∀ i : Int, 33≤i → i≤5+560*(s.length:Int) →
      row (replay x s) i=row (replay x t) i) : s=t := by
  induction s generalizing x t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at r
    | cons b t =>
      have l : s.length=t.length := by simpa using r
      have k := band h s.length
      rw [List.length_cons] at p
      have z := p (address x s.length) (by omega) (by omega)
      have m := recordedBit h b t
      rw [←l] at m
      rw [recordedBit h,m] at z
      have f : a=b := by
        exact (show ∀ i j k : Bool, (i ^^ j)=(i ^^ k) → j=k by decide) _ _ _ z
      subst b
      rw [replay,replay] at p
      exact congrArg (List.cons a) (ih (stays h a) l (fun i e f => p i e (by omega)))

end Rule30.Quick.LampCross
