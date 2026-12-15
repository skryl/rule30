import Rule30.TwoFiveLatchStream
import Rule30.TwoReachLatch
import Rule30.TwoReachFirstCount

/-!
An append-only series of possible first halts. Each condition
is one program flag or one threshold for one register. Delete the
always-true padding. A false terminal test after each batch keeps
the series growing even if no compatible first halt has this length.
-/
namespace Rule30.Two.Reach.Fast.Stream
open Ray (Label Table State)
open Paths (Atom Path)
open Feedback.Five.Latch
variable {m : Nat}

structure Pin (m : Nat) where
  last : Bool
  source : Option (Atom m)

def Pin.resolve (v : Atom m → Bool) (a : Pin m) : Test :=
  ⟨a.last,a.source.elim false v⟩

def real (u : List (Atom m)) := u.filter fun a => decide (a≠.one)
def path (q : Label m) (w : Path m) : List (Pin m) :=
  (real (front true q w)).map (fun a => ⟨false,some a⟩)++[⟨true,some (exit q w)⟩]
def stages (q : Label m) (h : Nat) :=
  (First.batch q h).flatMap (path q)++[Pin.mk true none]

def layout (q : Label m) : Nat → List (Pin m)
  | 0 => stages q 0
  | h+1 => layout q h++stages q (h+1)

theorem grows (q : Label m) (h : Nat) : h<(layout q h).length := by
  induction h with
  | zero => simp [layout,stages]
  | succ h ih =>
    rw [layout,stages,List.length_append,List.length_append,List.length_cons]
    omega

theorem later (q : Label m) {i h : Nat} (l : i≤h) :
    ∃ u, layout q h=layout q i++u := by
  induction h with
  | zero => rw [show i=0 by omega];exact ⟨[],by simp⟩
  | succ h ih =>
    by_cases e : i=h+1
    · rw [e];exact ⟨[],by simp⟩
    obtain ⟨u,g⟩ := ih (by omega)
    exact ⟨u++stages q (h+1),by rw [layout,g,List.append_assoc]⟩

def series (q : Label m) (v : Atom m → Bool) : Series where
  word h := (layout q h).map (Pin.resolve v)
  grows h := by rw [List.length_map];exact grows _ _
  later := by
    intro i h l
    obtain ⟨u,g⟩ := later q l
    exact ⟨_,by rw [g,List.map_append]⟩

theorem real_ok (p : Table m) (s : State m) (u : List (Atom m)) :
    (real u).all (Paths.read p s.x s.y)=u.all (Paths.read p s.x s.y) := by
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  constructor
  · intro g a h
    by_cases l : a=.one
    · subst a;rfl
    exact g a (List.mem_filter.mpr ⟨h,decide_eq_true l⟩)
  exact fun g a h => g a (List.mem_filter.mp h).1

def act (p : Table m) (s : State m) (u : List (Pin m)) :=
  (tape (u.map (Pin.resolve (Paths.read p s.x s.y)))).action

theorem append (p : Table m) (s : State m) (u v : List (Pin m)) (i : Feedback.Five.State) :
    act p s (u++v) i=act p s v (act p s u i) := by
  rw [act,List.map_append,compose];rfl

theorem one (p : Table m) (s : State m) (w : Path m) (won : Bool) :
    act p s (path s.pc w) (level won true)=level (won || Paths.valid p s w) true := by
  let v := Paths.read p s.x s.y
  have f : (path s.pc w).map (Pin.resolve v)=
      continued v (real (front true s.pc w))++[Test.mk true (v (exit s.pc w))] := by
    rw [path,List.map_append,List.map_map];rfl
  change (tape ((path s.pc w).map (Pin.resolve v))).action _=_
  rw [f,compose,partial_result,close,Bool.true_and]
  unfold v
  rw [real_ok,← Pool.clause_ok true,form,List.all_append,List.all_cons,List.all_nil,Bool.and_true]

theorem many (p : Table m) (s : State m) (ws : List (Path m)) (won : Bool) :
    act p s (ws.flatMap (path s.pc)) (level won true)=
      level (won || ws.any (Paths.valid p s)) true := by
  induction ws generalizing won with
  | nil => rw [List.any_nil,Bool.or_false];rfl
  | cons w ws ih => rw [List.flatMap_cons,append,one,ih,List.any_cons,Bool.or_assoc]

theorem marker (p : Table m) (s : State m) (w : Bool) :
    act p s [⟨true,none⟩] (level w true)=level w true := by
  change (tape [⟨true,false⟩]).action _=_
  rw [close];simp

theorem returns (p : Table m) (s : State m) (h : Nat) (won : Bool) :
    act p s (stages s.pc h) (level won true)=
      level (won || (First.batch s.pc h).any (First.verdict p s)) true := by
  rw [stages,append,many,marker]
  have e : (First.batch s.pc h).any (First.verdict p s)=(First.batch s.pc h).any (Paths.valid p s) := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨w,g,a⟩
      exact ⟨w,g,((Bool.and_eq_true _ _).mp a).2⟩
    rintro ⟨w,g,a⟩
    exact ⟨w,g,by rw [First.verdict,(First.member g).2.2,Bool.true_and,a]⟩
  rw [e]

theorem endState (p : Table m) (s : State m) (h : Nat) :
    act p s (layout s.pc h) 4=level ((First.through s.pc h).any (First.verdict p s)) true := by
  induction h with
  | zero =>
    rw [show (4:Feedback.Five.State)=level false true by rfl,layout,returns,Bool.false_or,First.through]
  | succ h ih => rw [layout,append,ih,returns,First.through,List.any_append]

end Rule30.Two.Reach.Fast.Stream
