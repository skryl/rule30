import Rule30.TwoFeedbackBranchPlay

/-!
An arbitrary string of branch-bit writes may be superimposed on the
autonomous run for causal tests. At most one zero cell is inverted
per lap. The absolute detector time is independent of all writes.
-/
namespace Rule30.Two.Feedback.Control.Branch
open Wall (detector)
open Boundary (trace send)

variable {Q : Type} (p : Schedule Q)

def groups (q : Q) : Nat → Nat → List Word
  | 0,h => [Boundary.finish p q h]
  | x+1,h => Boundary.code p q h::groups (p.next q) x (h-1)

def driven (q : Q) (b : Bool) (y : Nat) (e : Script) : Nat → Bool
  | 0 => p.accept q (level y ((e 0).getD b))
  | x+1 =>
    let c := (e 0).getD b
    driven (p.next q) (changePC p q c y) (update p q c y) (skip e) x

theorem natural (q : Q) (b : Bool) (y x : Nat) :
    driven p q b y idle x=accepts p q b y x := by
  induction x generalizing q b y with
  | zero => rfl
  | succ x ih => exact ih _ _ _

theorem grouped (q : Q) (x h : Nat) : (groups p q x h).flatten=trace p q x h := by
  induction x generalizing q h with
  | zero => simp [groups,trace]
  | succ x ih => rw [groups,List.flatten_cons,ih,trace]

theorem positive (q : Q) (x h : Nat) : ∀ w∈groups p q x h, 0<w.length := by
  induction x generalizing q h with
  | zero =>
    intro w u
    simp [groups] at u
    subst w
    have b := Boundary.length p q 0 h
    rw [trace] at b
    omega
  | succ x ih =>
    intro w u
    rw [groups,List.mem_cons] at u
    rcases u with rfl|v
    · have b := Boundary.code_ok p q h 0;omega
    exact ih _ _ _ v

theorem recoded {h : Nat} {l : Level} (a : legal h l) (o : Option Bool) :
    legal h (recode l o) ∧ value h (recode l o)=value h l ∧ high (recode l o)=o.getD (high l) := by
  cases o with
  | none => exact ⟨a,rfl,rfl⟩
  | some b => exact reset a b

theorem run_score (q : Q) {h : Nat} {l : Level} (a : legal h l) (e : Script) (x : Nat) :
    score (groups p q x h) e l=pair false (!driven p q (high l) (value h l) e x) := by
  induction x generalizing q h l e with
  | zero =>
    obtain ⟨u,v,w⟩ := recoded a (e 0)
    have b := Boundary.output p q 0 h (recode l (e 0))
    rw [agrees p q u,v,w,accepts] at b
    exact b
  | succ x ih =>
    obtain ⟨u,v,w⟩ := recoded a (e 0)
    obtain ⟨t,j,k⟩ := step_ok p q u
    rw [v,w] at j k
    rw [groups,score,(Boundary.code_ok p q h _).2.2,ih _ t,← j,← k]
    rfl

def movie (q : Q) (b : Bool) (x y : Nat) (e : Script) (t : Nat) :=
  play (padding p q x y) (lengths (groups p q x (y-1))) e
    ((encoding p q).row (Feedback.input x y b)) t

theorem original (q : Q) (b : Bool) (x y t : Nat) :
    movie p q b x y idle t=run ((encoding p q).row (Feedback.input x y b)) t := ordinary_play _ _ _ _

theorem arbitrary (q : Q) (b : Bool) (x y : Nat) (e : Script) (t : Nat) :
    detector.fires (movie p q b x y e t) ↔ t=13*extent p q x y+4 ∧ driven p q b y e x=true := by
  have a := compiled (groups p q x (y-1)).flatten (level y b)
  have g := run_score p q (initial y b).1 e x
  rw [(initial y b).2.1,(initial y b).2.2] at g
  have f := full a (positive p q x (y-1)) e (by rw [g,(read_bits _ _).1]) t
  have j : ∀ c : Bool, pair false (!c)=0 ↔ c=true := by decide
  rw [g,grouped,j] at f
  rw [movie,launch]
  exact f

/-- A constraint of this particular three-letter alphabet. The Y
trajectory is independent of the branch bit. -/
theorem same_y (q : Q) (b c : Bool) (y : Nat) : update p q b y=update p q c y := by
  unfold update select
  by_cases h : y≤1
  · rw [if_pos h,if_pos h,if_pos h,if_pos h]
    have u := parity (compile (p.transfer q)) (level y b) (level y c)
      (by rw [level,level,(read_bits _ _).1,(read_bits _ _).1])
    rw [(compiler (p.valid q)).2.2.2] at u
    rw [u]
  rw [if_neg h,if_neg h]

/-- With the low output bit prescribed, the live label can be
an arbitrary Boolean function of the two incoming bits. -/
def decision (k : Bool) (f : Bool → Bool → Bool) := classify k (fun i => f (high i) (low i))

theorem choices (k : Bool) (f : Bool → Bool → Bool) (b y : Bool) :
    Allowed (decision k f) ∧ (compile (decision k f)).length=6 ∧
      eval (compile (decision k f)) (pair y b)=pair k (f b y) := by
  unfold decision
  refine ⟨available _ _,(uniform _ _).1,?_⟩
  rw [(uniform _ _).2,classify,(read_bits _ _).2,(read_bits _ _).1]

end Rule30.Two.Feedback.Control.Branch
