import Rule30.QuickIssueSearch
import Rule30.QuickPaceStop

/-!
A fixed cell immediately after the two NAND inputs selects an
unbounded stream of commands. Each selected pair sets the length
of the next instruction through the actual two-cell register.
-/
namespace Rule30.Quick.Issue
open StripBits

def tag (x : Nat) := x.testBit 0 && (x.testBit 3 ^^ (x.testBit 4 || x.testBit 5))

variable {x : Nat}

private theorem first (hx : Ready x) (h t : Nat)
    (no : tag x=false) (phase : t%8=0) :
    Has (allowed h t) (frame (row x) 0 h) := by
  have e (k : Nat) (l : k<6) :
      frame (row x) 0 h ((h+(k+1))%13)=x.testBit k := by
    rw [site _ _ _ _ (by omega),show ((0+(k+1):Nat):Int)=1+↑k by omega]
    exact right 0 x k
  have z : frame (row x) 0 h (h%13) = true := by
    simpa using (site (row x) 0 h 0 (by decide)).trans (show row x (↑(0+0:Nat))=true by rfl)
  have v : (x.testBit 0 || !x.testBit 2)=true := by
    cases a : x.testBit 0
    · rw [hx.2 a];rfl
    rfl
  unfold Has allowed
  simp only [phase, if_neg (by decide : (0:Nat)≠7), if_neg (by decide : ¬(0:Nat)≠0),
    Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,full,mask_bit,z,
    e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),
    e 5 (by decide),hx.1,Bool.xor_self,Bool.true_and,Bool.true_xor,Bool.not_false,v]
  change (!tag x)=true
  rw [no];rfl

private theorem checkAt (a : Ready x) (h t : Nat)
    (no : t%8=0 → tag (word x (t/8)) = false) :
    Has (allowed h t) (frame (run (row x) t) 0 h) := by
  by_cases phase : t%8=0
  · have r : run (row x) t = row (word x (t/8)) := by
      simpa only [show 8*(t/8)=t by omega] using a.round (t/8)
    rw [r]
    exact first (a.stable (t/8)) h t (no phase) phase
  have b : run (row x) t 0 = clock t := by
    have eq := a.phase (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at eq
    rw [eq,center,clock,clock,Nat.mod_mod]
  have e : frame (run (row x) t) 0 h (h%13) = clock t := by
    simpa using (site (run (row x) t) 0 h 0 (by decide)).trans (by simpa using b)
  simp only [Has,allowed,if_pos phase]
  split <;> simp [Nat.testBit_xor,mask_bit,full,e,clock, *]

private theorem validTrial (a : Ready x) (t h : Nat)
    (no : ∀ i, 8*i ≤ t+h → tag (word x i) = false) :
    Covers (run (row x) t) 0 h (trial t h) := by
  induction h generalizing t with
  | zero =>
    exact ⟨checkAt a 0 t (fun _ => no _ (by omega)),trivial⟩
  | succ h ih =>
    exact ⟨checkAt a _ _ (fun _ => no _ (by omega)),ih (t+1) (fun i hi => no _ (by omega))⟩

private theorem trial_size (t h : Nat) : (trial t h).length=h+1 := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih => rw [trial,List.length_cons,ih]

theorem found (a : Ready x) : ∃ i < 9, tag (word x i) = true := by
  apply Classical.byContradiction
  intro no
  have cov := validTrial a 0 64 (fun i hi =>
    Bool.eq_false_iff.mpr fun eq => no ⟨i,by omega,eq⟩)
  exact cov.sound (by simp [trial_size]) 2 6 bound

def command (u : Row) := Pace.clocked.fires u ∧ u 5=true
def pattern (a b : Bool) := Pace.marker [a,b,true]

theorem fires (a b : Bool) (u : Row) :
    (pattern a b).fires u ↔ command u ∧ u 2=false ∧ u 3=a ∧ u 4=b := by
  rw [pattern,Pace.prior]
  constructor
  · rintro ⟨v,k,h⟩
    exact ⟨⟨v,h ⟨2,by simp⟩⟩,k,h ⟨0,by simp⟩,h ⟨1,by simp⟩⟩
  rintro ⟨⟨v,t⟩,k,r,s⟩
  refine ⟨v,k,?_⟩
  rintro ⟨j,h⟩
  change j<3 at h
  match j with
  | 0 => exact r
  | 1 => exact s
  | 2 => exact t
  | _+3 => omega

theorem bit (x : Nat) : Pace.input x 5=(x.testBit 3 ^^ (x.testBit 4 || x.testBit 5)) := by
  rw [Pace.input,run,run,step]
  rfl

theorem timing (r : Ready x) (t : Nat) :
    command (run (row x) t) ↔ t%8=1 ∧ tag (word x (t/8))=true := by
  rw [command,Pace.timing r,and_assoc]
  apply and_congr_right
  intro h
  have e : run (row x) t=Pace.input (word x (t/8)) := by
    rw [Pace.input,←r.round,←run_add,show 8*(t/8)+1=t by omega]
  rw [e,bit,tag,Bool.and_eq_true];rfl

theorem active (r : Ready x) (h : tag x=true) : Pace.Active x :=
  ⟨r,((Bool.and_eq_true _ _).mp h).1⟩

theorem data (r : Ready x) (h : tag x=true) :
    (pattern (Pace.firstBit x) (Pace.secondBit x)).fires (Pace.input x) ∧
    Pace.Computes (Pace.input x) := by
  have a := active r h
  have c : command (Pace.input x) := (timing r 1).mpr ⟨rfl,h⟩
  rw [fires]
  refine ⟨⟨c,(Pace.read a).2.1,?_⟩,Pace.computes a⟩
  rw [Pace.input,r.partial 1 (by decide)]
  exact ⟨rfl,rfl⟩

theorem recurring (r : Ready x) (n : Nat) :
    ∃ i, n≤i ∧ i<n+9 ∧ ∃ a b,
    (pattern a b).fires (run (row x) (8*i+1)) ∧
    Pace.Computes (run (row x) (8*i+1)) := by
  obtain ⟨i,l,t⟩ := found (r.stable n)
  refine ⟨n+i,by omega,by omega,Pace.firstBit (word (word x n) i),
    Pace.secondBit (word (word x n) i),?_⟩
  rw [run_add,r.round,word_add]
  exact data ((r.stable n).stable i) t

end Rule30.Quick.Issue
