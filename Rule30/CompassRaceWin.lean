import Rule30.CompassRaceContact

/-!
The observer compares the distances returned by a fixed finite list
of competitors. The proof uses a scale and a residual integer.
Neither that integer nor the tap positions occur in the test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Queue (Panel)

def Win (x : Row) (s : Int) (u : Nat) (cs : List Nat) (b : Nat) :=
  b∈cs ∧ ∃ d, Leg x s u b d ∧
    ∀ n∈cs, n≠b → ∃ z, Leg x s u n z ∧ z<d

def Ready (x : Row) (s : Int) (u : Nat) (cs : List Nat) (t : Nat) :=
  ∀ n∈cs, ∃ d, Leg x s u n d ∧ u*n+d/2<t

theorem determined {x : Row} {s : Int} {u b c : Nat} {cs : List Nat}
    (p : Win x s u cs b) (q : Win x s u cs c) : b=c := by
  by_cases e : b=c
  · exact e
  obtain ⟨i,d,h,v⟩ := p
  obtain ⟨j,l,g,w⟩ := q
  obtain ⟨z,r,a⟩ := v c j (Ne.symm e)
  obtain ⟨y,k,f⟩ := w b i e
  have := unique r g
  have := unique k h
  omega

def Signal (q : Panel) (x : Row) (N : Nat) :=
  ∀ a i m : Nat, N+a=2^i*(2*m+1) → q.touch (q.after x a) i

theorem stream (q : Panel) (s : Nat) : Signal q (q.stream s) s := by
  intro a i m h
  rw [q.clock,h]
  exact q.tagged ..

theorem pilot (s : Nat) : Signal HeadPilot.q (HeadPilot.live s) s := by
  intro a i m h
  rw [Ring.advance,Queue.Panel.touch,Ring.reset,h,Ring.lower _ _ (Ring.left i)]
  exact HeadPilot.q.tagged i m |>.elim (fun _ b => ⟨Nat.dvd_mul_right ..,b⟩)

theorem trace {q : Panel} {x : Row} {k r n i m : Nat}
    (a : Signal q x (2^k*r)) (h : r+n=2^i*(2*m+1)) :
    Leg x q.source (unit q k) n (q.distance (k+i)) := by
  have z := a (2^k*n) (k+i) m (by rw [←Nat.mul_add,h,Nat.pow_add,Nat.mul_assoc])
  rw [Leg,unit,Nat.mul_assoc]
  exact contact z

theorem speed (q : Panel) (k n i : Nat) :
    unit q k*n+q.distance (k+i)/2 < unit q k*(n+2^i) := by
  have b := short q (k+i)
  rw [unit,Nat.pow_add,←Nat.mul_assoc] at b
  rw [Nat.mul_add]
  exact Nat.add_lt_add_left b _

end Rule30.Rotor.Front.Pair.Compass.Race
