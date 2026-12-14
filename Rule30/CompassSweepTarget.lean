import Rule30.CompassChimeEncoding

/-!
Search the zero positions of the binary rank in increasing order.
At each visited position j, equal records j and j+1 stop the search.
The records lie in different words.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (state index Words)

def hit (n i : Nat) := !n.testBit i && !n.testBit (i+2)
def target (n : Nat) := Odometer.first (hit n) (n.log2+1)
def step (n : Nat) := n ^^^ (2^(target n+1)-1)
def next (u : Words) := u.toggle (target u.rank)
def mismatch (n i : Nat) := (state n).record i ^^ (state n).record (i+1)

theorem bits (n i : Nat) : mismatch n i=(n.testBit i ^^ n.testBit (i+2)) := by
  rw [mismatch,Gray.record,Gray.record]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem valid (n : Nat) :
    n.testBit (target n)=false ∧ n.testBit (target n+2)=false := by
  have e : hit n (target n)=true := by
    have g := (Odometer.first_spec (hit n) (n.log2+1)).2.2
    change hit n (target n)=false → target n=n.log2+1 at g
    cases u : hit n (target n)
    · rw [g u,hit,Watched.short n _ (by omega),Watched.short n _ (by omega)] at u
      contradiction
    rfl
  simpa [hit] using e

theorem minimal {n i : Nat} (a : n.testBit i=false) (b : n.testBit (i+2)=false) :
    target n≤i := by
  by_cases h : i<target n
  · have g : hit n i=false := (Odometer.first_spec (hit n) (n.log2+1)).2.1 i h
    simp [hit,a,b] at g
  omega

theorem below {n i : Nat} (h : i<target n) (a : n.testBit i=false) :
    n.testBit (i+2)=true := by
  cases b : n.testBit (i+2)
  · have := minimal a b
    omega
  rfl

theorem small {n i : Nat} (h : i<index n) : n.testBit i=true := by
  have v := Gray.control n i (Nat.le_of_lt h)
  rw [decide_eq_false (by omega)] at v
  simpa using v

theorem zero {n j : Nat} (h : j=index n) : n.testBit j=false := by
  have v := Gray.control n j (Nat.le_of_eq h)
  rw [decide_eq_true h] at v
  simpa using v

theorem begins (n : Nat) : index n≤target n := by
  by_cases p : target n<index n
  · have u := small p
    rw [(valid n).1] at u
    contradiction
  omega

theorem choose {n j : Nat} (h : j=index n) :
    mismatch n j=n.testBit (j+2) ∧ mismatch n j=decide (j<target n) := by
  rw [bits,zero h,Bool.false_xor]
  have p := begins n
  by_cases v : j<target n
  · rw [decide_eq_true v,below v (zero h)];simp
  rw [decide_eq_false v,show j=target n by omega,(valid n).2];simp

theorem equal (n : Nat) : mismatch n (target n)=false := by
  rw [bits,(valid n).1,(valid n).2];rfl

theorem options (j : Nat) (x y : Bool) (high : Words) :
    ∃ n, high.rank≤n ∧ j=index n ∧ (state n).record j=x ∧
      (state n).record (j+1)=y ∧ decide (j<target n)=(x ^^ y) ∧
      (∀ i, (state n).record (i+(j+3))=high.record i) := by
  obtain ⟨n,a,b,c,d,e⟩ := Gray.independent j x y high
  exact ⟨n,a,b,c,d,by rw [←(choose b).2,mismatch,c,d],e⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep
