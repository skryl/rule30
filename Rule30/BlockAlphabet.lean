import Rule30.BlockCoverage
import Rule30.BlockSurvey

/-!
A product alphabet containing a blank tile cannot impose nontrivial
local validity checks when the duration in the eastward frame is not
divisible by 32. Every block may be independently chosen. We also give
a version with an arbitrary fixed offset.
-/

namespace Rule30.BlockCut
open Arithmetic Ruler Checked

variable {L : Row → Prop} {p m : Nat} {a b : Int} {x : Row}

private theorem selected (h : p%32≠0) :
    ∃ q r, p=q*r ∧ r%2=1 ∧ (q=1 ∨ q=2 ∨ q=4 ∨ q=8 ∨ q=16) := by
  by_cases b : p%2=1
  · exact ⟨1,p,by simp [b]⟩
  by_cases d : p%4=2
  · exact ⟨2,p/2,by omega,by omega,by simp⟩
  by_cases e : p%8=4
  · exact ⟨4,p/4,by omega,by omega,by simp⟩
  by_cases f : p%16=8
  · exact ⟨8,p/8,by omega,by omega,by simp⟩
  exact ⟨16,p/16,by omega,by omega,by simp⟩

/-- At a sufficiently distant free join all finite strings must be
possible to its west, on the joint hypotheses below. -/
theorem unrestricted (s : Complete L) (f : FiniteEast L) (l : L empty)
    (h : Splice L a) (c : Closed L p) (o : p%32≠0) (ok : L x)
    (e : Center.Edge x b) (far : a+81920 < b) : Reach L a := by
  obtain ⟨q,r,rfl,odd,t⟩ := selected o
  have u := reduce s f odd c
  rcases t with t|t|t|t|t <;> subst q
  · exact once l h u ok e (by omega)
  · exact coverage (by decide) (by decide) verified covers2 l u ok e h
      (by change a + 10240 < b;omega)
  · exact coverage (by decide) (by decide) verified covers4 l u ok e h
      (by change a + 20480 < b;omega)
  · exact coverage (by decide) (by decide) verified covers8 l u ok e h
      (by change a + 40960 < b;omega)
  · exact coverage (by decide) (by decide) verified covers16 l u ok e h far

/-- Membership of a code word depends only on its m physical bits. -/
def Width (m : Nat) (A : Tape → Prop) := ∀ ⦃x y⦄, Agree m x y → A x → A y

def west (m : Nat) (k : Int) := -(k*(m:Int))

/-- A whole array of independently legal blocks with their ends at
0, ±m, ±2m, ... . At offset s add s to each of those ends. -/
def Tiles (m : Nat) (A : Tape → Prop) (x : Row) (s : Int) :=
  ∀ k : Int, A (strip x (s+west m k) 0)

def bank (m : Nat) (A : Tape → Prop) (x : Row) :=
  Tiles m A x 0 ∧ ∀ i>0, x i=false

variable {A : Tape → Prop} {k : Int}

theorem bank.empty (m : Nat) (h : A (fun _ => false)) : bank m A empty :=
  ⟨fun _ => h,fun _ _ => rfl⟩

theorem bank.complete (w : Width m A) : Complete (bank m A) := by
  intro y s
  constructor
  · intro k
    obtain ⟨z,b,c⟩ := s (west m k-m)
    apply w _ (b.1 k)
    intro i hi
    exact (c _ (by omega)).symm
  · obtain ⟨z,b,c⟩ := s 0
    intro i hi
    rw [c _ (by omega),b.2 _ hi]

theorem bank.finite (m : Nat) (A : Tape → Prop) : FiniteEast (bank m A) :=
  fun _ b => ⟨0,b.2⟩

private theorem ends (h : k < a) : west m a + m ≤ west m k := by
  have g := Int.mul_le_mul_of_nonneg_right (show k+1≤a by omega) (show 0≤(m:Int) by omega)
  rw [Int.add_mul,Int.one_mul] at g
  unfold west
  omega

theorem bank.splice (w : Width m A) (k : Int) : Splice (bank m A) (west m k) := by
  intro x y h g
  let z : Row := fun i => if i ≤ west m k then x i else y i
  refine ⟨z,⟨?_,?_⟩,fun i hi => if_pos hi,fun i hi => if_neg (by omega)⟩
  · intro a
    by_cases r : a<k
    · have v := ends (m:=m) r
      apply w _ (g.1 a)
      intro i hi
      exact (if_neg (by omega)).symm
    · have v : west m a ≤ west m k := by
        by_cases e : a=k
        · subst a; omega
        have v := ends (m:=m) (show k<a by omega)
        omega
      apply w _ (h.1 a)
      intro i hi
      exact (if_pos (by omega)).symm
  · intro i hi
    simp [z,h.2 i hi,g.2 i hi]

theorem bank.closed (h : ∀ x, Tiles m A x 0 → Tiles m A (run x p) p) :
    Closed (bank m A) p := by
  intro x b
  constructor
  · intro k
    have e : strip (frame x p) (0+west m k) 0 = strip (run x p) (↑p+west m k) 0 := by
      funext i
      simp only [strip,Cascade.frame,run,Ruler.frame]
      congr 1;omega
    rw [e];exact h _ b.1 k
  · intro i hi
    have e := Cascade.ahead x 0 b.2 p (-i) (by omega)
    simpa [Cascade.frame,frame,Int.add_comm] using e

def single (m : Nat) (v : Tape) : Row := fun i =>
  if -(m:Int)<i ∧ i≤0 then v (-i).toNat else false

theorem bank.single (w : Width m A) (z : A (fun _ => false)) {v : Tape} (h : A v) :
    bank m A (BlockCut.single m v) := by
  constructor
  · intro k
    by_cases eq : k=0
    · subst k
      apply w _ h
      intro i hi
      simp [strip,Cascade.frame,run,west,BlockCut.single,hi]
    · apply w _ z
      intro i hi
      have o : west m k≤-(m:Int) ∨ (m:Int)≤west m k := by
        by_cases s : 0<k
        · left
          have t := ends (m:=m) s
          simp [west] at t ⊢;omega
        · right
          simpa [west] using ends (m:=m) (show k<0 by omega)
      unfold strip Cascade.frame
      rw [run,BlockCut.single,if_neg (by omega)]
  · intro i hi
    simp [BlockCut.single,show ¬i≤0 by omega]

private theorem isolated {v : Tape} {i : Nat} (hi : i<m) (b : v i=true) :
    ∃ a, Center.Edge (single m v) a := by
  have claim (n : Nat) (u : Int) (e : single m v u=true) (l : u≤-(m:Int)+n) :
      ∃ a, Center.Edge (single m v) a := by
    induction n generalizing u with
    | zero =>
      rw [single,if_neg (by omega)] at e
      contradiction
    | succ n ih =>
      by_cases h : ∃ i, i<u ∧ single m v i=true
      · obtain ⟨j,g,c⟩ := h
        exact ih _ c (by omega)
      · exact ⟨u,e,fun j l => Bool.eq_false_iff.mpr (fun z => h ⟨j,l,z⟩)⟩
  apply claim m (-(i:Int)) _ (by omega)
  rw [single,if_pos (by omega)]
  simpa using b

/-- No proper, nontrivial product alphabet containing the blank block
survives this update. There is no bound on block size or code density. -/
theorem alphabet (mpos : 0<m) (w : Width m A) (z : A (fun _ => false))
    (active : ∃ v, A v ∧ ∃ i<m, v i = true)
    (step : ∀ x, Tiles m A x 0 → Tiles m A (run x p) p)
    (time : p%32≠0) : ∀ v, A v := by
  obtain ⟨v,a,i,u,c⟩ := active
  obtain ⟨b,e⟩ := isolated u c
  let k : Int := 81921 + (-b).toNat
  have pos : 0≤k := by unfold k;omega
  have g := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤m by omega) pos
  rw [Int.mul_one] at g
  have far : west m k + 81920 < b := by unfold k west at *;omega
  have r := unrestricted (bank.complete w) (bank.finite m A) (bank.empty m z)
    (bank.splice w k) (bank.closed step) time (bank.single w z a) e far
  intro y
  obtain ⟨x,d,f⟩ := r m y
  apply w f
  simpa using d.1 k


private def rebase (o : Int) (x : Row) : Row := fun i => x (o+i)

private theorem rebase_step (o : Int) (x : Row) (t : Nat) (i : Int) :
    run (rebase o x) t i = run x t (o+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [run,Rule30.step,ih,Int.add_sub_assoc,Int.add_assoc]

private theorem rebase_strip (o : Int) (x : Row) (t : Nat) (i : Int) :
    strip (run (rebase o x) t) i 0 = strip (run x t) (o+i) 0 := by
  funext j
  simp only [strip,Cascade.frame,run,Int.natCast_zero,Int.add_zero,rebase_step,Int.add_sub_assoc]

/-- A drift s and clock p can be repeated until the sampled blocks
again line up with the eastward rays. -/
theorem realign {s : Int} {n : Nat}
    (h : ∀ x, Tiles m A x 0 → Tiles m A (run x p) s)
    (sync : (m:Int) ∣ ((p:Int)-s)*n) (x : Row) (v : Tiles m A x 0) :
    Tiles m A (run x (p*n)) (p*n) := by
  have passes (r : Nat) : Tiles m A (run x (p*r)) (s*r) := by
    induction r with
    | zero => simpa [run] using v
    | succ r ih =>
      have a : Tiles m A (rebase (s*r) (run x (p*r))) 0 := by
        intro k
        have e := rebase_strip (s*r) (run x (p*r)) 0 (0+west m k)
        simp only [run,Int.zero_add] at e
        rw [Int.zero_add,e]
        exact ih k
      intro k
      have b := h _ a k
      rw [rebase_strip] at b
      rw [Nat.mul_succ,run_add,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_assoc]
      exact b
  obtain ⟨c,d⟩ := sync
  rw [Int.sub_mul] at d
  intro k
  have a := passes n (k-c)
  unfold west at *
  rw [Int.sub_mul,Int.mul_comm c] at a
  rwa [show s*↑n + (-(k*↑m-↑m*c)) = (p:Int)*↑n+ -(k*↑m) by omega] at a

/-- The drift version only needs one repeat count n that realigns
the boundaries with pn not divisible by 32. -/
theorem drift {s : Int} {n : Nat} (mpos : 0<m) (w : Width m A)
    (z : A (fun _ => false)) (active : ∃ v, A v ∧ ∃ i<m, v i=true)
    (step : ∀ x, Tiles m A x 0 → Tiles m A (run x p) s)
    (sync : (m:Int) ∣ ((p:Int)-s)*n) (small : (p*n)%32≠0) : ∀ v, A v :=
  alphabet mpos w z active (by simpa using (realign step sync)) small

/-- In particular if 32 does not divide width times duration this
holds for every signed offset, including a stationary block array. -/
theorem all_offsets {s : Int} (mpos : 0<m) (w : Width m A)
    (z : A (fun _ => false)) (active : ∃ v, A v ∧ ∃ i<m, v i=true)
    (step : ∀ x, Tiles m A x 0 → Tiles m A (run x p) s)
    (small : (p*m)%32≠0) : ∀ v, A v :=
  drift mpos w z active step ⟨p-s,Int.mul_comm _ _⟩ small

end Rule30.BlockCut
