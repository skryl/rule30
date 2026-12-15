import Rule30.TwoFiveLatchRun
import Rule30.TwoReachPoolGate

/-!
A direct physical test per path literal. The last literal is always
the terminal label, so it can check HALT while resetting the prefix
for the next path. State 0 is absorbing, including on the reset.
-/
namespace Rule30.Two.Reach.Fast
open Feedback.Five.Latch
open Paths (Path Atom beginAt)
open Ray (Table Label State)

variable {m : Nat}

def continued (v : Atom m → Bool) (xs : List (Atom m)) :=
  xs.map fun a => Test.mk false (v a)

def front (small : Bool) (q : Label m) (w : Path m) :=
  let u := Pool.tests (beginAt q) w
  if small then Pool.compact u else u

def exit (q : Label m) (w : Path m) : Atom m := .terminal (Pool.last (beginAt q) w)

theorem form (small : Bool) (q : Label m) (w : Path m) :
    Pool.clause small q w=front small q w++[exit q w] := by
  cases small with
  | false => rw [Pool.clause,if_neg (by decide),Pool.draft];rfl
  | true => rfl

def block (small : Bool) (q : Label m) (v : Atom m → Bool) (w : Path m) :=
  continued v (front small q w)++[Test.mk true (v (exit q w))]

def scan (small : Bool) (q : Label m) (v : Atom m → Bool) (ws : List (Path m)) :=
  ws.flatMap (block small q v)

def script (small : Bool) (p : Table m) (s : State m) (h : Nat) :=
  scan small s.pc (Paths.read p s.x s.y) (Pool.pool s.pc h)

theorem partial_result (v : Atom m → Bool) (xs : List (Atom m)) (won good : Bool) :
    (tape (continued v xs)).action (level won good)=level won (good && xs.all v) := by
  induction xs generalizing good with
  | nil => simp only [List.all_nil,Bool.and_true];rfl
  | cons a xs ih =>
    unfold continued at *
    rw [List.map_cons,tape,Feedback.Five.Device.apply_seq,gate,if_neg (by decide),ih,
       List.all_cons,Bool.and_assoc]

theorem close (b w v : Bool) :
    (tape [Test.mk true b]).action (level w v)=level (w || (v && b)) true := by
  rw [tape,Feedback.Five.Device.apply_seq,gate,if_pos rfl];rfl

theorem branch (small : Bool) (p : Table m) (s : State m) (w : Path m) (won : Bool) :
    (tape (block small s.pc (Paths.read p s.x s.y) w)).action (level won true)=
    level (won || Paths.valid p s w) true := by
  rw [block,compose,partial_result,close,Bool.true_and,← Pool.clause_ok small,form,
    List.all_append,List.all_cons,List.all_nil,Bool.and_true]

theorem folded (small : Bool) (p : Table m) (s : State m) (ws : List (Path m)) (won : Bool) :
    (tape (scan small s.pc (Paths.read p s.x s.y) ws)).action (level won true)=
    level (won || ws.any (Paths.valid p s)) true := by
  induction ws generalizing won with
  | nil => rw [List.any_nil,Bool.or_false];rfl
  | cons w ws ih =>
    unfold scan at *
    rw [List.flatMap_cons,compose,branch,ih,List.any_cons,Bool.or_assoc]

theorem terminal (small : Bool) (p : Table m) (s : State m) (h : Nat) :
    (tape (script small p s h)).action 4=0 ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  rw [show (4:Feedback.Five.State)=level false true by rfl,script,folded,Bool.false_or,
    ← Pool.exists_path]
  cases (Pool.pool s.pc h).any (Paths.valid p s) <;> decide

theorem size (small : Bool) (q : Label m) (h : Nat) (v : Atom m → Bool)
    (ws : List (Path m)) (g : ∀ w ∈ ws, w ∈ Pool.pool q h) :
    (scan small q v ws).length=Pool.width small m h*ws.length := by
  induction ws with
  | nil => simp [scan]
  | cons w ws ih =>
    have b := Pool.clause_size small (g w List.mem_cons_self)
    rw [form,List.length_append] at b
    have a := ih (fun u l => g u (List.mem_cons_of_mem _ l))
    unfold scan at a ⊢
    rw [List.flatMap_cons,List.length_append,a,block,continued,List.length_append,List.length_map,
      List.length_cons,List.length_cons,Nat.mul_succ]
    simp only [List.length_cons,List.length_nil] at *
    omega

def count (small : Bool) (q : Label m) (h : Nat) :=
  Pool.width small m h*(Pool.pool q h).length

theorem length (small : Bool) (p : Table m) (s : State m) (h : Nat) :
    (script small p s h).length=count small s.pc h := size _ _ _ _ _ (fun _ g => g)

def turns (small : Bool) (q : Label m) (h : Nat) := 2*count small q h+106
def deadline (small : Bool) (q : Label m) (h : Nat) := 13*(2049*turns small q h)+4
def install (small : Bool) (p : Table m) (s : State m) (h : Nat) := row (script small p s h) 4

theorem quadratic (q : Label m) (h : Nat) :
    turns true q h≤2*((2*(m+1)+5)*Pool.cap m h)+106 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Pool.pool_bound q h))) _

theorem date (small : Bool) (p : Table m) (s : State m) (h : Nat) :
    (tape (script small p s h)).date=deadline small s.pc h := by
  unfold Feedback.Five.Device.date Feedback.Five.Device.delay Feedback.Five.Device.turns
  rw [cost,length]
  unfold deadline turns
  omega

theorem pulse (small : Bool) (p : Table m) (s : State m) (h t : Nat) :
    Feedback.Five.detector.fires (run (install small p s h) t) ↔
    t=deadline small s.pc h ∧ ∃ u, u≤h ∧ stopped p (iterateSource (step p) s u) := by
  rw [install,row,Feedback.Five.Device.pulse,date,terminal]

theorem bounded (small : Bool) (p : Table m) (s : State m) (h : Nat) :
    Feedback.Five.detector.eventually (install small p s h) ↔
      ∃ u, u≤h ∧ stopped p (iterateSource (step p) s u) := by
  rw [install,row,Feedback.Five.Device.eventually,terminal]

end Rule30.Two.Reach.Fast
