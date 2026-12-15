import Rule30.TwoColumnTrial
import Rule30.TwoReachDwellCount

/-!
A row-independent schedule for all tables with the same label count,
entry and declared operand range. A candidate is allowed whenever
some input in the entire square [0,B)² can satisfy its bounds.
The actual input contributes two separate unary interval signals.
Two further signals check its edges and its final instruction.
-/
namespace Rule30.Two.Column.Path
open Ray (Label Table State)
open Reach
open Reach.First.Resident (enabled)
open Paths (beginAt)
variable {m : Nat}

def capacity (s : State m) := 2^((max s.x s.y).log2+1)

def covers (s : State m) (b : Nat) := s.x<b ∧ s.y<b

theorem fits (s : State m) : covers s (capacity s) := by
  have l : max s.x s.y<capacity s := Nat.lt_log2_self
  unfold covers
  omega

def allowed (q : Label m) (b : Nat) (w : Paths.Path m) :=
  let u := Paths.draft (beginAt q) w
  (List.range b).any (fun x => Pool.admit true x u) &&
    (List.range b).any (fun y => Pool.admit false y u)

def batch (q : Label m) (b h : Nat) := (First.batch q h).filter (allowed q b)

def trial (p : Table m) (s : State m) (w : Paths.Path m) : Trial :=
  let a := beginAt s.pc
  let u := Pool.tests a w
  ⟨true,u.all (Pool.tableOnly p),Pool.admit true s.x u,Pool.admit false s.y u,
    decide (p (Pool.last a w)=.halt)⟩

theorem trial_ok (p : Table m) (s : State m) (w : Paths.Path m) :
    (trial p s w).accept=Paths.valid p s w := by
  rw [Paths.valid,Paths.check,Pool.draft,List.all_append,List.all_cons,List.all_nil,
    Pool.split_tests]
  simp [Trial.accept,trial,Paths.read]

variable {s : State m} {q : Label m} {b h : Nat} {w : Paths.Path m}

theorem allowed_iff :
    allowed q b w=true ↔ ∃ x<b, ∃ y<b, enabled (m:=m) ⟨q,x,y⟩ m q w=true := by
  simp only [allowed,Bool.and_eq_true,List.any_eq_true,List.mem_range,enabled,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,u,a⟩,y,v,d⟩
    exact ⟨x,u,y,v,⟨by simp,a⟩,d⟩
  rintro ⟨x,u,y,v,⟨_,a⟩,d⟩
  exact ⟨⟨x,u,a⟩,y,v,d⟩

theorem keep (g : covers s b) {p : Table m} (v : Paths.valid p s w=true) :
    allowed s.pc b w=true := by
  rw [Paths.valid,Paths.check,Pool.split_tests,Bool.and_eq_true,Bool.and_eq_true] at v
  exact allowed_iff.mpr ⟨s.x,g.1,s.y,g.2,by simp [enabled,v.1.2,v.2]⟩

theorem member (g : w∈batch q b h) : w.length=h ∧ First.active w=true :=
  let a := First.member (List.mem_filter.mp g).1
  ⟨a.1,a.2.2⟩

theorem accepted (p : Table m) (g : w∈batch s.pc b h) :
    (trial p s w).accept=true ↔ First.verdict p s w=true := by
  rw [trial_ok,First.verdict,(member g).2,Bool.true_and]

theorem exists_iff (p : Table m) (g : covers s b) :
    (∃ w∈batch s.pc b h, (trial p s w).accept=true) ↔ First.atStep p s h := by
  rw [← First.batch_eval,List.any_eq_true]
  constructor
  · rintro ⟨u,v,a⟩
    exact ⟨_,(List.mem_filter.mp v).1,(accepted p v).mp a⟩
  rintro ⟨u,v,a⟩
  have z := keep g ((Bool.and_eq_true _ _).mp a).2
  have k : u∈batch s.pc b h := List.mem_filter.mpr ⟨v,z⟩
  exact ⟨_,k,(accepted p k).mpr a⟩

theorem distinct (q : Label m) (b h : Nat) : (batch q b h).Nodup :=
  List.Pairwise.filter _ (List.Pairwise.filter _ (Pool.distinct _ _))

end Rule30.Two.Column.Path
