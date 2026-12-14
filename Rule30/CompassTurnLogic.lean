import Rule30.CompassGrayEncoding

/-!
A two-way update on an interleaved register. At the first zero of
the reflected Gray rank, read the following two binary bits. If
both are zero, change the next record instead of the current one.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index selected boundary)
open Tally (point indexed)

def branch (n j : Nat) := decide (n/2^(j+1)%4=0)
def target (n : Nat) := index n+(branch n (index n)).toNat
def trial (n j p : Nat) := n+1+2^(j+1)*p
def step (n : Nat) := trial n (index n) (branch n (index n)).toNat
def next (u : Words) := u.toggle (target u.rank)

theorem trials (n j : Nat) : trial n j 0=n+1 ∧ trial n j 1=n+1+2^(j+1) :=
  by simp [trial]

theorem progress (n : Nat) : n<step n := by unfold step trial;omega

theorem starts {n j : Nat} (h : j=index n) :
    n+1=2^j*(2*(n/2^(j+1))+1) := by
  obtain ⟨k,v⟩ := boundary n
  have b := (HeadContact.split v).2.2.1
  rw [h,b,v]

theorem address {n j k : Nat} (h : n+1=2^j*(2*k+1)) :
    j=index n ∧ branch n j=decide (k%4=0) := by
  rw [branch,(HeadContact.split h).2.2.1]
  exact ⟨(selected h).symm,rfl⟩

theorem follows {n j k : Nat} (h : n+1=2^j*(2*k+1)) :
    n+2^j=point (j+1) k := by
  rw [←Gray.odd,Tally.increment,point,←h,Nat.add_sub_cancel]

theorem terms {n j : Nat} (h : j=index n) :
    (state n).record j=decide (n/2^(j+1)%2=1) ∧
    (state n).record (j+1)=
      (decide (n/2^(j+1)%2=1) ^^ decide (n/2^(j+1)/2%2=1)) := by
  let m := n/2^(j+1)
  have a : n=point j (2*m) := by rw [point,←starts h,Nat.add_sub_cancel]
  constructor
  · conv => lhs;rw [a,Gray.position,show 2*m%2=0 by omega,show 2*m/2=m by omega]
    simp [m]
  have g := Gray.suffix n (j+1) 0
  rw [Nat.zero_add] at g
  rw [g,Gray.record,Nat.testBit_zero,Nat.testBit_add_one,Nat.testBit_zero]

theorem inputs {n j : Nat} (h : j=index n) :
    branch n j=(!(state n).record j && !(state n).record (j+1)) := by
  obtain ⟨a,b⟩ := terms h
  rw [branch,a,b]
  by_cases c : n/2^(j+1)%2=1
  · simp [c,show n/2^(j+1)%4≠0 by omega]
  by_cases d : n/2^(j+1)%4=0
  · simp [c,d,show n/2^(j+1)/2%2≠1 by omega]
  simp [c,d,show n/2^(j+1)/2%2=1 by omega]

theorem all_inputs (j : Nat) (x y : Bool) (high : Words) :
    ∃ n, high.rank≤n ∧ j=index n ∧ (state n).record j=x ∧
      (state n).record (j+1)=y ∧ branch n j=(!x && !y) ∧
      (∀ i, (state n).record (i+(j+3))=high.record i) := by
  obtain ⟨n,a,b,c,d,e⟩ := Gray.independent j x y high
  exact ⟨n,a,b,c,d,by rw [inputs b,c,d],e⟩

theorem promoted {n j : Nat} (h : j=index n) (b : branch n j=true) :
    j+1=index (n+2^j) ∧ (n+2^j+1).testBit j=false := by
  let m := n/2^(j+1)
  have z : m%4=0 := of_decide_eq_true b
  have a := follows (starts h)
  have f : n+2^j+1=2^(j+1)*(2*(m/2)+1) := by
    rw [a,indexed,show 2*(m/2)=m by omega]
  refine ⟨(selected f).symm,?_⟩
  rw [((Gray.bits f j).1 (by omega)).2,decide_eq_false (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Turn
