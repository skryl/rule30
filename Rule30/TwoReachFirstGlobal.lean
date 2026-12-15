import Rule30.TwoReachFirstRelease
import Rule30.TwoReachFirstMachine
import Rule30.TwoBarringtonStreamMachine
import Rule30.TwoReachUniqueGrid

/-!
A single stream of pins for every two-counter machine. At stage t
interleave batches with t+1=(h+1)·stride(m), where the label count
is m+1 and the exact candidate time is h. A leading literal matches
the table dimension and start label. Exactly one clause in the
whole stream can contribute.
-/
namespace Rule30.Two.Reach.First.Global
open Barrington (runPins Cycle)
open Barrington.Uniform (Atom values lift lifted)
open Ray (Table Label State)
open Unique (Piece Implements choose)
open Pulse.Five (Formula)
variable {m : Nat}

def query (n : Nat) (q : Label n) (w : Paths.Path n) : Formula Atom :=
  if active w then .both (.atom (.entry n q)) (lift (term q w)) else .zero

def clause (n : Nat) (q : Label n) (w : Paths.Path n) : Piece Atom := fun cycle =>
  Barrington.compile (query n q w) cycle false

def batchAt (t n : Nat) (q : Label n) :=
  if due t n then batch q (seen t n) else []

theorem batchAt_distinct (t n : Nat) (q : Label n) : (batchAt t n q).Nodup := by
  rw [batchAt]
  split
  · exact List.Pairwise.filter _ (Pool.distinct _ _)
  exact List.nodup_nil

def group (t n : Nat) (q : Label n) := choose (batchAt t n q) (clause n q)
def table (t n : Nat) := choose (Paths.labels n) (group t n)
def stage (t : Nat) := choose (List.range (t+1)) (table t)
def stages : Flow.Stages Atom := fun t => stage t .a

def flag (v : Atom → Bool) (n : Nat) (q : Label n) (w : Paths.Path n) :=
  (query n q w).eval v
def atLabel (v : Atom → Bool) (t n : Nat) (q : Label n) :=
  (batchAt t n q).any (flag v n q)
def atTable (v : Atom → Bool) (t n : Nat) := (Paths.labels n).any (atLabel v t n)
def report (v : Atom → Bool) (t : Nat) := (List.range (t+1)).any (atTable v t)
def accepted (v : Atom → Bool) (t : Nat) := (List.range (t+1)).any (report v)

variable (p : Table m) (s : State m)

theorem match_input (w : Paths.Path m) :
    flag (values p s) m s.pc w=verdict p s w := by
  unfold flag query verdict
  cases e : active w <;> simp [Formula.eval,values,lifted,term_ok]

theorem gate {n : Nat} {q : Label n} {w : Paths.Path n}
    (e : flag (values p s) n q w=true) : n=m ∧ q.val=s.pc.val := by
  unfold flag query at e
  split at e
  · rw [Formula.eval,Bool.and_eq_true,Formula.eval,values,decide_eq_true_eq] at e
    exact e.1
  contradiction

theorem group_ok (t n : Nat) (q : Label n) :
    Implements (values p s) (group t n q) (atLabel (values p s) t n q) := by
  apply Unique.choose_ok (batchAt_distinct t n q)
  · intro w cycle z
    rw [clause,Barrington.correct,Bool.xor_false,flag]
  intro w r g u
  obtain ⟨e,l⟩ := gate p s g
  subst n
  have eq : q=s.pc := Fin.ext l
  subst q
  rw [match_input] at g u
  exact unique _ _ _ _ g u

theorem label_ok (t n : Nat) (q : Label n) :
    atLabel (values p s) t n q=true ↔ n=m ∧ q.val=s.pc.val ∧ due t n=true ∧ atStep p s (seen t n) := by
  by_cases d : due t n=true
  · simp only [atLabel,batchAt,if_pos d,d,if_true,true_and]
    constructor
    · rw [List.any_eq_true]
      rintro ⟨w,f,g⟩
      obtain ⟨e,l⟩ := gate p s g
      subst n
      have eq : q=s.pc := Fin.ext l
      subst q
      rw [match_input] at g
      exact ⟨rfl,rfl,(batch_eval _ _ _).mp (List.any_eq_true.mpr ⟨w,f,g⟩)⟩
    rintro ⟨e,l,g⟩
    subst n
    have eq : q=s.pc := Fin.ext l
    subst q
    obtain ⟨w,u⟩ := List.any_eq_true.mp ((batch_eval _ _ _).mpr g)
    exact List.any_eq_true.mpr ⟨w,u.1,by rw [match_input];exact u.2⟩
  simp [atLabel,batchAt,d]

theorem table_ok (t n : Nat) :
    Implements (values p s) (table t n) (atTable (values p s) t n) := by
  apply Unique.choose_ok (Unique.labels_distinct _) (group_ok p s t n)
  intro q r u g
  exact Fin.ext (((label_ok p s _ _ _).mp u).2.1.trans ((label_ok p s _ _ _).mp g).2.1.symm)

theorem table_flag (t n : Nat) :
    atTable (values p s) t n=true ↔ n=m ∧ due t n=true ∧ atStep p s (seen t n) := by
  rw [atTable,List.any_eq_true]
  constructor
  · rintro ⟨q,_,v⟩
    obtain ⟨e,_,g⟩ := (label_ok _ _ _ _ _).mp v
    exact ⟨e,g⟩
  rintro ⟨e,g⟩
  subst n
  exact ⟨s.pc,Pool.label_mem _,(label_ok p s _ _ _).mpr ⟨rfl,rfl,g⟩⟩

theorem stage_ok (t : Nat) : Implements (values p s) (stage t) (report (values p s) t) := by
  apply Unique.choose_ok List.nodup_range (table_ok p s t)
  intro n r e g
  exact ((table_flag p s _ _).mp e).1.trans ((table_flag p s _ _).mp g).1.symm

theorem report_iff (t : Nat) :
    report (values p s) t=true ↔ due t m=true ∧ atStep p s (seen t m) := by
  rw [report,List.any_eq_true]
  constructor
  · rintro ⟨n,_,v⟩
    obtain ⟨rfl,g⟩ := (table_flag _ _ _ _).mp v
    exact g
  rintro ⟨l,g⟩
  have u := (unique_time ((on_time _ _).mp l)).2.2
  exact ⟨m,List.mem_range.mpr (by omega),(table_flag _ _ _ _).mpr ⟨rfl,l,g⟩⟩

theorem exclusive (i j : Nat) (u : report (values p s) i=true)
    (v : report (values p s) j=true) : i=j := by
  obtain ⟨a,g,f⟩ := (report_iff p s i).mp u
  obtain ⟨b,h,k⟩ := (report_iff p s j).mp v
  have eq : seen i m=seen j m := by
    rcases Nat.lt_trichotomy (seen i m) (seen j m) with l|l|l
    · exact False.elim (k _ l g)
    · exact l
    exact False.elim (f _ l h)
  rw [on_time,eq] at a
  rw [on_time] at b
  omega

theorem accepted_iff (t : Nat) :
    accepted (values p s) t=true ↔
      ∃ i, release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  rw [accepted,List.any_eq_true]
  constructor
  · rintro ⟨r,l,e⟩
    rw [List.mem_range] at l
    obtain ⟨b,g,_⟩ := (report_iff _ _ _).mp e
    rw [on_time] at b
    exact ⟨_,by omega,g⟩
  rintro ⟨i,l,e⟩
  obtain ⟨j,b,g⟩ := (early p s i).mpr ⟨i,by omega,e⟩
  have w : release m j≤release m i := Nat.mul_le_mul_right _ (Nat.succ_le_succ b)
  have z : 0<release m j := Nat.mul_pos (Nat.succ_pos _) (positive m)
  obtain ⟨v,r,_⟩ := unique_time (show release m j-1+1=release m j by omega)
  exact ⟨_,List.mem_range.mpr (by omega),(report_iff _ _ _).mpr ⟨r,by rw [v];exact g⟩⟩

end Rule30.Two.Reach.First.Global
