import Rule30.WatchUnroll

/-!
The same orbit performs as many actual decrements as there were
blocks in the original row. At each step it carries a live data bit
twelve cells to the left. The final decrement exposes the first 01.
-/
namespace Rule30.Watched.Control.Twelve

abbrev after := iterateSource move
def phase (q : Bool) (n : Nat) := q ^^ decide (n%2=1)
def seed (n x : Nat) := state 0 (pack n x)

variable {x : Nat} {q : Bool}

theorem phase_next (q : Bool) (n : Nat) : phase q (n+1)=phase (!q) n := by
  unfold phase
  have a : decide ((n+1)%2=1)=(!decide (n%2=1)) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [a]
  cases q <;> cases decide (n%2=1) <;> rfl

theorem active (h : x.testBit 0=true) (n : Nat) : (after x n).testBit 0=true := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => exact ih (consume h).2

theorem Tag.after (h : Tag x q) (n : Nat) : Tag (Twelve.after x n) (phase q n) := by
  induction n generalizing x q with
  | zero => simpa [phase] using h
  | succ n ih => rw [phase_next];exact ih h.step

theorem drain (h : x.testBit 0=true) (n k : Nat) :
    safe (10*n) (pack (k+n) x)=true ∧
      go (10*n) (pack (k+n) x)=pack k (after x n) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,f⟩ := consume h
    obtain ⟨u,v⟩ := through p (k+n)
    have a : pack (k+(n+1)) x=pack (k+n) (block x) := by
      rw [←Nat.add_assoc,combine (k+n) 1];rfl
    rw [a,Nat.mul_succ,Nat.add_comm (10*n), (combined _ _ _).1,
      (combined _ _ _).2,u,v,Bool.true_and]
    exact ih f

theorem transport (h : x.testBit 0=true) (n k : Nat) :
    Gap (seed (k+n) x) (30*n) (seed k (after x n)) := by
  obtain ⟨u,v⟩ := drain h n k
  have p := follow u
  rw [v,show 3*(10*n)=30*n by omega] at p
  exact p

theorem report (h : x.testBit 0=true) (n : Nat) : First (seed n x) (30*n) := by
  have p := transport h n 0
  rw [Nat.zero_add] at p
  exact p.report ((gate _).mpr (active h n))

theorem read (n x i : Nat) :
    seed n x (1+↑(12*n+i))=x.testBit i := by
  rw [seed,right,←Nat.testBit_shiftRight,extract]

theorem signal (h : Tag x q) (n k : Nat) :
    run (seed (k+n) x) (30*n) (4+↑(12*k))=phase q n ∧
      run (seed (k+n) x) (30*n) (1+↑(12*k))=true := by
  rw [(transport h.odd n k).eq,show (4:Int)+↑(12*k)=1+↑(12*k+3) by omega]
  exact ⟨(read _ _ _).trans (h.after n).value,(read k _ 0).trans (active h.odd n)⟩

theorem grows {i : Nat} (h : Top x i) (n : Nat) : Top (after x n) (i+42*n) := by
  induction n generalizing x i with
  | zero => exact h
  | succ n ih =>
    have e : Top (block x) (i+12) := by
      have k (j : Nat) : (block x).testBit (j+12)=x.testBit j := by
        rw [Nat.add_comm,←Nat.testBit_shiftRight]
        exact congrArg (fun z => Nat.testBit z j) (extract 1 x)
      refine ⟨(k _).trans h.1,?_⟩
      intro j hj
      rw [show j=j-12+12 by omega,k,h.2 _ (by omega)]
    have z {y j : Nat} (r : Nat) (p : Top y j) : Top (go r y) (j+3*r) := by
      induction r generalizing y j with
      | zero => exact p
      | succ r ih =>
        rw [go_next,Nat.mul_succ,show j+(3*r+3)=j+3+3*r by omega]
        exact ih (((p.tick false).tick true).tick true)
    rw [Nat.mul_succ,show i+(42*n+42)=i+12+3*10+42*n by omega]
    exact ih (z 10 e)

end Rule30.Watched.Control.Twelve
