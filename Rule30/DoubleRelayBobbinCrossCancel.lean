import Rule30.DoubleRelayBobbinCrossRun

/-! The two packed commands erase in phase one. Matching parities
permit another multiplication of both registers. A mismatch cancels
the second register and then the first. The trigger can be delayed by
arbitrarily many complete growing rounds. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false

def cancel : Control := ⟨0,0⟩
def pair (x y : Nat) : State := ⟨false,x,y⟩
def up (x : Nat) := 5*x/2
def raised (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => raised (up x) k

def Gap (x y d : Nat) := x=y+d ∨ y=x+d

theorem matched (x y : Nat) (h : x%2=y%2) :
    turn cancel (pair x y)=pair (up x) (up y) := by
  by_cases a : y%2=1
  · simp [turn,finish,mid,cancel,pair,rotate,h,a,scale,expand,up]
  simp [turn,finish,mid,cancel,pair,rotate,h,a,scale,expand,up]
  omega

theorem mismatch (x y : Nat) (h : x%2≠y%2) :
    turn cancel (pair x y)=⟨true,(5*x+1)/2,0⟩ := by
  by_cases a : y%2=1
  · have b : x%2≠1 := by omega
    simp [turn,finish,mid,cancel,pair,rotate,b,a,scale,expand]
    omega
  have b : x%2=1 := by omega
  simp [turn,finish,mid,cancel,pair,rotate,b,a,scale,expand]

theorem erase (x : Nat) : turn cancel ⟨true,x,0⟩=⟨true,0,0⟩ := by
  simp [turn,finish,mid,cancel,scale,expand,rotate]

theorem more (x k : Nat) (h : 0<x) : x+k≤raised x k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [raised]
    have z : x+1≤up x := by unfold up;omega
    have := ih (up x) (by omega)
    omega

theorem together (x k : Nat) :
    state cancel (pair x x) k=pair (raised x k) (raised x k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [state,matched _ _ rfl,ih,raised]

theorem multiplyGap (x y d : Nat) (e : Gap x y (2*d)) :
    x%2=y%2 ∧ Gap (up x) (up y) (5*d) := by
  unfold Gap at *
  unfold up
  omega

theorem through (x y k d : Nat) (e : Gap x y (2^k*d)) :
    state cancel (pair x y) k=pair (raised x k) (raised y k) ∧
    Gap (raised x k) (raised y k) (5^k*d) := by
  induction k generalizing x y d with
  | zero => exact ⟨rfl,e⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc] at e
    obtain ⟨a,g⟩ := multiplyGap _ _ _ e
    rw [Nat.mul_left_comm] at g
    rw [state,matched _ _ a,raised,raised,Nat.pow_succ,Nat.mul_assoc]
    exact ih _ _ _ g

private theorem factor (n : Nat) (h : 0<n) : ∃k d,n=2^k*d ∧ d%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n%2=1
    · exact ⟨0,n,by simp,l⟩
    obtain ⟨k,d,e,o⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨k+1,d,?_,o⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,←e]
    omega

theorem difference (x y : Nat) (h : x≠y) : ∃k d,Gap x y (2^k*d) ∧ d%2=1 := by
  obtain ⟨k,d,e,o⟩ := factor (x-y+(y-x)) (by omega)
  exact ⟨k,d,by unfold Gap;omega,o⟩

theorem trigger (x y k d : Nat) (e : Gap x y (2^k*d)) (o : d%2=1) :
    state cancel (pair x y) (k+1)=⟨true,(5*raised x k+1)/2,0⟩ ∧
    state cancel (pair x y) (k+2)=⟨true,0,0⟩ := by
  have w : (5^k*d)%2=1 := by
    clear e
    induction k with
    | zero => simpa
    | succ k ih => rw [Nat.pow_succ,Nat.mul_comm (5^k) 5,Nat.mul_assoc];omega
  obtain ⟨a,g⟩ := through _ _ _ _ e
  have f : raised x k%2≠raised y k%2 := by unfold Gap at g;omega
  have v : state cancel (pair x y) (k+1)=⟨true,(5*raised x k+1)/2,0⟩ := by
    rw [successor,a,mismatch _ _ f]
  exact ⟨v,by rw [successor,v,erase]⟩

theorem unequal (x y : Nat) : Stops cancel (pair x y) ↔ x≠y ∨ x=0 := by
  rw [terminal]
  constructor
  · rintro ⟨k,e⟩
    by_cases a : x=y
    · subst y
      rw [together] at e
      have z : raised x k=0 := e.1
      right
      by_cases b : x=0
      · exact b
      have := more x k (by omega)
      omega
    exact Or.inl a
  intro u
  by_cases h : x=y
  · have z : x=0 := by omega
    exact ⟨0,z,h.symm.trans z⟩
  obtain ⟨k,d,e,o⟩ := difference x y h
  exact ⟨k+2,by rw [(trigger _ _ _ _ e o).2];exact ⟨rfl,rfl⟩⟩

theorem compare (x y : Nat) (h : 0<x) :
    Stops cancel (pair x y) ↔ x≠y := by
  rw [unequal];omega

end Rule30.DoubleRelay.Bobbin.Cross
