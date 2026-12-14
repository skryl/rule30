import Rule30.QuickDecadeRun
import Rule30.QuickPace

/-!
The terminal clock computes NAND every ten ticks. From the second
pass onward each gate is enabled. A one in the highest occupied cell
moves ten places right per pass. A pass is injective on the full word.
-/
namespace Rule30.Quick.Decade

variable {x y n : Nat} {f : Schedule}

theorem agree {t : Nat} (f : Schedule) (h : Agree x y (n+t)) :
    Agree (word x f t) (word y f t) n := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [word,word]
    apply Agree.tick
    apply ih
    rw [show n+1+t=n+(t+1) by omega]
    exact h

theorem length {k : Nat} (h : Watched.Top x k) (f : Schedule) (n : Nat) :
    Watched.Top (word x f n) (k+n) := by
  induction n with
  | zero => exact h
  | succ m ih => exact ih.tick _

theorem unique (h : word x f n=word y f n) : x=y := by
  induction n with
  | zero => exact h
  | succ t ih =>
    let u := word x f t
    let v := word y f t
    let b := u.log2+v.log2+1
    have a : Watched.Short u b := fun i hi => Watched.short u i (by unfold b at hi;omega)
    have c : Watched.Short v b := fun i hi => Watched.short v i (by unfold b at hi;omega)
    apply ih
    exact (Watched.peel_sound (y:=word x f (t+1)) (c:=(f t).1) (fun _ => rfl) a).symm.trans
      ((congrArg (fun z => Watched.peel z b) h).trans
        (Watched.peel_sound (c:=(f t).1) (fun _ => rfl) c))

def cycle : Schedule := fun i => (clock i,false)
def next (x : Nat) := word x cycle 10
def round (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => next (round x k)

def row (x : Nat) := packed (ground 0) x
def output (x : Nat) := nand ((word x cycle 1).testBit 2) ((word x cycle 1).testBit 3)

abbrev Claim (x : Nat) :=
  (word x cycle 9).testBit 0=false ∧
  (next x).testBit 0=true ∧ (next x).testBit 1=true ∧
  (x.testBit 0=true →
    (word x cycle 7).testBit 1=output x ∧
    (word x cycle 8).testBit 0=(!output x) ∧ (word x cycle 8).testBit 1=output x)

private theorem led (x i : Nat) :
    (word x cycle 8).testBit (i+1)=(Quick.next x).testBit (i+1) := by
  change (Watched.tick true (Quick.sweep x 7)).testBit (i+1)=
    (Watched.tick false (Quick.sweep x 7)).testBit (i+1)
  rw [Watched.tick_next,Watched.tick_next]

theorem claim (a : Ready x) : Claim x := by
  let r := (Quick.next x).testBit 0
  have q : (Quick.sweep x 7).testBit 1=r := a.at7.2
  have e : (word x cycle 8).testBit 0=(!r) := by
    change (Watched.tick true (Quick.sweep x 7)).testBit 0=_
    rw [Watched.tick_zero,a.at7.1,q]
    cases r <;> rfl
  have f : (word x cycle 8).testBit 1=r := (led x 0).trans a.next.1
  have g : (word x cycle 9).testBit 0=false := by
    change (Watched.tick true (word x cycle 8)).testBit 0=_
    rw [Watched.tick_zero,e,f]
    cases r <;> rfl
  have h : (word x cycle 9).testBit 1=true := by
    change (Watched.tick true (word x cycle 8)).testBit (0+1)=_
    rw [Watched.tick_next,e,f,led x 1]
    cases z : r with
    | true => rfl
    | false => rw [a.next.2 z]; rfl
  have j : (next x).testBit 0=true := by
    change (Watched.tick false (word x cycle 9)).testBit 0=_
    rw [Watched.tick_zero,g,h]; rfl
  have k : (next x).testBit 1=true := by
    change (Watched.tick false (word x cycle 9)).testBit (0+1)=_
    rw [Watched.tick_next,g,h];rfl
  refine ⟨g,j,k,?_⟩
  intro v
  have p : output x=r := (Pace.update ⟨a,v⟩).symm
  rw [p]
  exact ⟨q,e,f⟩

theorem ready (a : Ready x) : Ready (next x) := by
  have h := claim a
  unfold Ready
  rw [h.2.1,h.2.2.1]
  simp

theorem stable (a : Ready x) (n : Nat) : Ready (round x n) := by
  induction n with
  | zero => exact a
  | succ t ih => exact ready ih

theorem advance (a : Ready x) (t : Nat) (h : t≤10) :
    run (row x) t=packed (ground t) (word x cycle t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega),←restore t,one,word]
    · rfl
    unfold Matches
    by_cases u : t=9
    · rw [u,(claim a).1]
    have e : clock t=true := (show ∀ n : Fin 9, clock n.val=true by decide) ⟨t,by omega⟩
    simp [e]

theorem pass (a : Ready x) : run (row x) 10=row (next x) := by
  rw [advance a _ (by decide)]
  rfl

theorem full (a : Ready x) (n : Nat) : run (row x) (10*n)=row (round x n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,run_add,ih,pass (stable a k),round]

theorem phase (a : Ready x) (n t : Nat) (l : t≤10) :
    run (row x) (10*n+t)=packed (ground t) (word (round x n) cycle t) := by
  rw [run_add,full a,advance (stable a n) _ l]

theorem timing (a : Ready x) (t : Nat) :
    run (row x) t 0=decide (t%10≠9) := by
  obtain ⟨k,j,l,e⟩ : ∃ k j : Nat, j<10 ∧ t=10*k+j :=
    ⟨t/10,t%10,by omega,by omega⟩
  rw [e,phase a _ _ (by omega),show (10*k+j)%10=j by omega]
  exact (show ∀ d : Fin 10, ground d.val 0=decide (d.val≠9) by decide) ⟨j,l⟩

theorem low (a : Ready x) (t : Nat) (p : run (row x) t 0=false) :
    run (row x) t 1=false := by
  rw [timing a] at p
  have z : t%10=9 := by simp at p;exact p
  rw [show t=10*(t/10)+9 by omega,phase a _ _ (by decide)]
  exact (claim (stable a _)).1

theorem live (a : Ready x) (k : Nat) :
    let t := 10*(k+1)
    let r := nand (run (row x) (t+1) 3) (run (row x) (t+1) 4)
    run (row x) (t+7) 2=r ∧ run (row x) (t+8) 1=(!r) ∧ run (row x) (t+8) 2=r := by
  dsimp only
  rw [phase a _ 7 (by decide),phase a _ 8 (by decide),phase a _ 1 (by decide)]
  exact (claim (stable a (k+1))).2.2.2 (claim (stable a k)).2.1

theorem grows {k : Nat} (h : Watched.Top x k) (n : Nat) :
    Watched.Top (round x n) (k+10*n) := by
  induction n with
  | zero => exact h
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact length ih cycle 10

theorem injective (h : round x n=round y n) : x=y := by
  induction n with
  | zero => exact h
  | succ t ih => exact ih (unique (f:=cycle) (n:=10) h)

end Rule30.Quick.Decade
