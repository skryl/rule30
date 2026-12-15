import Rule30.DoubleRelayFerryPath

/-!
Read both unbounded amounts from one present row. A rail is counted
only until its first absent unit, so the two rails may be reused for
the same residual after the first depletion. The conserved quantity
identifies the accumulated transfer without consulting any past rows.
-/
namespace Rule30.Two.Ferry
open Recurrent
open Choice (board center distance bound)

def Job.track : Job → Bool → Nat
  | .pair x y,b => if b then y else x
  | .send r _,_ => r

theorem Job.height (j : Job) (b : Bool) : j.track b≤j.left := by
  cases j <;> cases b <;> simp [track,left] <;> omega

theorem Job.fall (j : Job) (b : Bool) (p : 0<j.track b) :
    j.next.track b=j.track b-1 := by
  cases j with
  | send => rfl
  | pair x y => cases b <;> cases x <;> cases y <;> first | rfl | contradiction

def Valid (s k : Nat) : Job → Prop
  | .pair x y => s=2*k+x+y
  | .send r q => 0<q ∧ s+q=2*k+r

variable {r : Row} {j : Job} {g : Bool} {s k n d : Nat}

theorem Valid.step (v : Valid s k j) (p : 0<j.left) : Valid s (k+1) j.next := by
  cases j with
  | send => simp only [Valid,Job.next,Job.left] at *;omega
  | pair x y =>
    cases x <;> cases y <;> simp only [Valid,Job.next,Job.left] at * <;> omega

theorem valid (x y k : Nat) (h : k≤max x y) : Valid (x+y) k (job x y k) := by
  rw [job];split <;> simp only [Valid] <;> omega

def unit (z : Row) (c : Int) (b : Bool) := if b then !z (c-11) else z (c-13)

theorem Ready.units (a : Ready r n j g d) (b : Bool) (i : Nat) (l : i≤j.track b) :
    unit (run (board r n d) (1040*i)) (center n d-480*i) b=decide (i<j.track b) := by
  induction i generalizing r n j g with
  | zero =>
    obtain ⟨p,q,_,_⟩ := a.launch
    have x := (Choice.positioned r n d 0 (-13)).trans p
    have y := (Choice.positioned r n d 0 (-11)).trans q
    cases b <;> cases j <;> simp [unit,Int.sub_eq_add_neg,x,y,Job.a,Job.track,Choice.code,
      Nat.pos_iff_ne_zero]
  | succ i ih =>
    have h := j.height b
    have e := a.exactSize
    cases n with
    | zero => omega
    | succ n =>
      have p := j.fall b (by omega)
      have u := ih a.next (by omega)
      rw [p] at u
      rw [Nat.mul_succ,Nat.add_comm _ 1040,run_add,Choice.turn,
        show center (n+1) d-480*↑(i+1:Nat)=center n d-480*i by unfold center distance;omega,u]
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

def probe (z : Row) (c : Int) (t : Nat) (b : Bool) (i : Nat) :=
  if i=0 ∧ t=5 then (if b then !z (c-7) else z (c-9))
  else unit (run z (1040*i-t)) (c-480*i) b

private theorem count_eq {f : Nat → Bool} {h : Nat} (m : Nat) (l : h≤m)
    (e : ∀ i≤h, f i=decide (i<h)) : Feedback.count f m=h := by
  induction m generalizing f h with
  | zero => rw [Feedback.count];omega
  | succ m ih =>
    rw [Feedback.count,e _ (by omega)]
    cases h with
    | zero => rfl
    | succ h =>
      rw [if_pos (decide_eq_true (by omega)),ih (h:=h) (by omega) (by
        intro i u;rw [e _ (by omega)];simp)]
      omega

def level (z : Row) (c : Int) (t : Nat) (b : Bool) :=
  Feedback.count (probe z c t b) (bound c)

theorem Ready.level (a : Ready r n j g d) (t : Nat) (p : t=0 ∨ t=5) (b : Bool) :
    Ferry.level (run (board r n d) t) (center n d) t b=j.track b := by
  apply count_eq
  · have := j.height b
    have e := a.exactSize
    unfold bound center distance;omega
  intro i l
  rw [probe]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    have x := (Choice.positioned r n d 5 (-9)).trans a.checks.1
    have y := (Choice.positioned r n d 5 (-7)).trans a.checks.2.1
    cases b <;> cases j <;> simp [Int.sub_eq_add_neg,x,y,Job.a,Job.track,Choice.code,
      Nat.pos_iff_ne_zero]
  rename_i h
  rw [← run_add,show t+(1040*i-t)=1040*i by omega,a.units b i l]

def identify (s k x y : Nat) : Job :=
  let q := 2*k+max x y-s
  if q=0 then .pair x y else .send (max x y) q

def readJob (z : Row) (c : Int) (t s k : Nat) :=
  identify s k (level z c t false) (level z c t true)

theorem Ready.readJob (a : Ready r n j g d) (v : Valid s k j) (t : Nat) (p : t=0 ∨ t=5) :
    Ferry.readJob (run (board r n d) t) (center n d) t s k=j := by
  rw [Ferry.readJob,a.level _ p,a.level _ p]
  cases j <;> simp only [identify,Job.track,Valid,if_true,if_false,Bool.false_eq_true] at * <;>
    split <;> first | rfl | omega | congr 1 <;> omega

end Rule30.Two.Ferry
