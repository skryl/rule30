import Rule30.CompassQueueBinary

/-! A fixed initialization strip from the rank tap eastwards
can be ready at at most one distinct rank. This holds for every
Fast clock, even with a nonperiodic western half. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
set_option Elab.async false

def Odd (j n : Nat) := ∃ k,n=2^j*(2*k+1)

structure Port where
  stop : Int
  pattern : Row
  delay : Nat

def picture (c : Clock) (n δ : Nat) := frame c.x (c.P*n+δ)

def Prepared (c : Clock) (a : Port) (j n : Nat) :=
  c.tap j<a.stop ∧ ∀ i,c.tap j≤i → i<a.stop → picture c n a.delay i=a.pattern i

def Ready (c : Clock) (a : Port) (j : Nat) := ∃ n,Odd j n ∧ Prepared c a j n

def Marks (x g : Row) (l r : Int) :=
  l<r ∧ x l≠g l ∧ ∀ i,l<i → i<r → x i=g i

variable {c : Clock} {j k n m : Nat} {a b : Port}

theorem binary (j : Nat) (w : List Bool) : Odd j (Queue.Binary.age j w) :=
  ⟨Queue.Binary.body w+2,by rw [Queue.Binary.age];congr 1⟩

theorem exactRay (c : Clock) (o : Odd j n) (δ : Nat) :
    Rightmost (picture c n δ) (frame c.x δ) (c.tap j) := by
  obtain ⟨u,rfl⟩ := o
  rw [picture,Ruler.add]
  apply Ruler.front
  change Rightmost (c.row (2^j*(2*u+1))) c.x (c.tap j)
  have z := c.stride 0 j (2*u+1)
  rw [Nat.zero_add,Clock.zero,decide_eq_true (show (2*u+1)%2=1 by omega),
      Bool.xor_true] at z
  refine ⟨by rw [z];simp,?_⟩
  have e := c.periodic 0 j (2*u+1)
  rwa [Nat.zero_add,Clock.zero] at e

theorem determined (o : Odd j n) :
    Prepared c a j n ↔ Marks (frame c.x a.delay) a.pattern (c.tap j) a.stop := by
  have g := exactRay c o a.delay
  constructor
  · rintro ⟨l,e⟩
    refine ⟨l,?_,fun i u r => (g.2 i u).symm.trans (e i (Int.le_of_lt u) r)⟩
    rw [←e _ (Int.le_refl _) l]
    exact Ne.symm g.1
  rintro ⟨l,f,e⟩
  refine ⟨l,fun i u r => ?_⟩
  rcases (show c.tap j=i ∨ c.tap j<i by omega) with h|h
  · subst i
    rw [Bool.eq_not_of_ne g.1,Bool.eq_not_of_ne f,Bool.not_not]
  exact (g.2 i h).trans (e i h r)

theorem canonical : Ready c a j ↔ Prepared c a j (2^j) := by
  have z : Odd j (2^j) := ⟨0,by simp⟩
  constructor
  · rintro ⟨v,o,e⟩
    exact (determined z).mpr ((determined o).mp e)
  exact fun g => ⟨_,z,g⟩

theorem sameHalf (c : Clock) (o : Odd j n) (p : Odd j m) (δ : Nat) :
    ∀ i,c.tap j≤i → picture c n δ i=picture c m δ i := by
  have x := exactRay c o δ
  have y := exactRay c p δ
  intro i l
  rcases (show c.tap j=i ∨ c.tap j<i by omega) with rfl|h
  · rw [Bool.eq_not_of_ne x.1,Bool.eq_not_of_ne y.1]
  exact (x.2 i h).trans (y.2 i h).symm

theorem tapes (c : Clock) (j δ : Nat) (v w : List Bool) :
    ∀ i,c.tap j≤i →
    picture c (Queue.Binary.age j v) δ i=picture c (Queue.Binary.age j w) δ i :=
  sameHalf c (binary _ _) (binary _ _) δ

theorem drift (x : Ready c a j) (y : Ready c b k)
    (l : j<k) (d : a.delay=b.delay) (p : a.pattern=b.pattern) :
    b.stop≤c.tap j := by
  obtain ⟨_,o,e⟩ := x
  obtain ⟨_,v,f⟩ := y
  have h := (determined o).mp e
  have g := (determined v).mp f
  rw [d,p] at h
  exact Int.le_of_not_gt (fun r => h.2.1 (g.2.2 _ (c.decreasing l) r))

theorem unique (x : Ready c a j) (y : Ready c a k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|l|l
  · have := drift x y l rfl rfl;have := (canonical.mp x).1;omega
  · exact l
  have := drift y x l rfl rfl;have := (canonical.mp y).1;omega

theorem capacity {js : List Nat} {ports : List Port} (d : js.Nodup)
    (h : ∀ i∈js,∃ a∈ports,Ready c a i) : js.length≤ports.length := by
  induction js generalizing ports with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    obtain ⟨a,p,g⟩ := h j List.mem_cons_self
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp p
    obtain ⟨z,n⟩ := List.nodup_cons.mp d
    have e : ∀ i∈js,∃ b∈l++r,Ready c b i := by
      intro i m
      obtain ⟨b,f,q⟩ := h i (List.mem_cons_of_mem _ m)
      refine ⟨b,?_,q⟩
      rw [List.mem_append,List.mem_cons] at f
      rcases f with u|rfl|u
      · exact List.mem_append_left _ u
      · exact (z ((unique g q).symm ▸ m)).elim
      exact List.mem_append_right _ u
    have v := ih n e
    rw [List.length_append] at v
    rw [List.length_cons,List.length_append,List.length_cons]
    omega

end Rule30.ForwardLoom.Bobbin.Guard
