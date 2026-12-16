import Rule30.PentaTollSwiftLine
import Rule30.PentaTollSwiftPermit

/-! A uniform threefold hold on the raw wire. The extra digit of
padding above each root means its parent's parent has no marker.
The parent itself is therefore shut. A static west program can use
that otherwise idle triple for the root, without admitting any of
the duplicate highs from a live source. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {α : Type} (c : Code α)

/-- There is no marker in any packed bit, or in the zero padding. -/
theorem unmarked (l : List Bool) (n : Nat) : distance n (pack l)=n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil =>
      have h := ih []
      change distance n 0=n at h
      rw [pack,distance,if_neg (by decide)]
      exact congrArg Nat.succ h
    | cons b l =>
      have h : b.toNat<2 := by cases b <;> decide
      rw [pack,distance,if_neg (by omega),show (9*pack l+b.toNat)/9=pack l by omega,ih]

def selectDigit (j : Nat) := if c.age (j/9)≤c.depth then c.tritAt j else 2
def openAt (j : Nat) := decide (c.age (j/9)≤c.depth ∧ j%3=c.selectDigit (j/9))
def filter (u : Nat → Bool) (j : Nat) := c.openAt j && u j

theorem digitLocal : Local (c.depth+1+c.depth) c.selectDigit := by
  intro j i
  have a := (Local.distanceLocal (c.depth+1)).trim.extend
    (show c.depth+1+1≤c.depth+1+c.depth by have := c.positive;omega) j i
  rw [selectDigit,selectDigit,c.tritLocal j i,age,age,a]

theorem openPeriod (j i : Nat) : c.openAt (j+c.period*i)=c.openAt j := by
  have a := (Local.distanceLocal (c.depth+1)).trim.extend
    (show c.depth+1+1≤c.window by unfold window;omega) j i
  have b := c.digitLocal.trim.extend (show c.depth+1+c.depth+1≤c.window by unfold window;omega) j i
  have t := Local.trit.extend (show 1≤c.window by unfold window;omega) j i
  rw [openAt,openAt,period,b,t,age,age,a]

theorem openRoot (a : α) (i : Nat) : c.openAt (c.period*i+c.root a)=true := by
  rw [Nat.add_comm,c.openPeriod,openAt,decide_eq_true_eq]
  have h : c.age (c.root a/9)=0 := c.endAge (by unfold root;omega)
  refine ⟨by omega,?_⟩
  rw [selectDigit,Nat.div_div_eq_div_mul,
    show c.root a/(9*9)=pack (c.encode a).reverse by unfold root;omega,age,unmarked,
    if_neg (by omega)]
  unfold root
  omega

variable {c} {j : Nat}

theorem openMarked (a : c.openAt j=true) : c.age j≤c.depth := by
  rw [openAt,decide_eq_true_eq] at a
  by_cases h : j%3=2
  · rw [c.endAge h];exact Nat.zero_le _
  apply c.marked
  rw [permit,decide_eq_true_eq]
  refine .inr ⟨a.1,?_⟩
  have b := a.2
  rw [selectDigit] at b
  split at b
  · exact b
  contradiction

theorem openDigit (a : c.openAt j=true) : c.selectDigit j=c.tritAt j := by
  rw [openAt,decide_eq_true_eq] at a
  rw [selectDigit,if_pos a.1]

theorem openCopy {k : Nat} (a : c.openAt (k/3)=true) (r : Nat) (l : r<3) :
    c.openAt (c.period+3*k+r)=true ↔ r=c.tritAt (k/3) := by
  have b := c.openPeriod (3*k+r) 1
  rw [Nat.mul_one] at b
  rw [show c.period+3*k+r=3*k+r+c.period by omega,b,openAt,decide_eq_true_eq,
    show (3*k+r)/9=k/3 by omega,show (3*k+r)%3=r by omega,openDigit a]
  exact and_iff_right (openMarked a)

theorem unique {k u v : Nat} (a : u<3) (b : v<3)
    (h : c.openAt (3*k+u)=true) (g : c.openAt (3*k+v)=true) : u=v := by
  rw [openAt,decide_eq_true_eq,show (3*k+u)/9=k/3 by omega] at h
  rw [openAt,decide_eq_true_eq,show (3*k+v)/9=k/3 by omega] at g
  omega

/-- This line has no access to the code, tokens, phase or control
trits. Each bit occupies exactly three consecutive input slots. -/
def hold (d : Nat) (v : Nat → Bool) (j : Nat) :=
  if j<d then false else v ((j-d)/3)

theorem hold_iff (d : Nat) (v : Nat → Bool) (j : Nat) :
    hold d v j=true ↔ ∃k r,r<3 ∧ v k=true ∧ j=d+3*k+r := by
  rw [hold]
  split
  · constructor
    · intro h;contradiction
    rintro ⟨_,_,_,_,_⟩
    omega
  constructor
  · intro a
    exact ⟨(j-d)/3,(j-d)%3,by omega,a,by omega⟩
  rintro ⟨k,r,l,a,e⟩
  rw [show (j-d)/3=k by omega]
  exact a

def Echo (c : Code α) (w : List α) (u v : Nat → Bool) :=
  ∀j,c.openAt j=true → u j=(c.seedBit w j || hold c.period v j)

variable {w : List α} {u v : Nat → Bool}

theorem Echo.line (p : c.Echo w u v)
    (active : ∀k,v k=true → c.filter u (k/3)=true) : c.Line w (c.filter u) v := by
  have valid (k : Nat) (h : v k=true) : c.openAt (k/3)=true :=
    ((Bool.and_eq_true _ _).mp (active k h)).1
  constructor
  intro j
  rw [filter,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    rw [p _ a,Bool.or_eq_true,c.seedBit_iff,hold_iff] at b
    obtain s|⟨k,r,l,h,rfl⟩ := b
    · exact .inl s
    have z := (openCopy (valid k h) r l).mp a
    exact .inr ⟨k,h,by rw [route,Nat.mul_one,z]⟩
  intro b
  have a : c.openAt j=true := by
    obtain ⟨i,l,rfl⟩|⟨k,h,rfl⟩ := b
    · exact c.openRoot _ _
    rw [route,Nat.mul_one]
    exact (openCopy (valid _ h) _ (c.tritBound _)).mpr rfl
  refine ⟨a,?_⟩
  rw [p _ a,Bool.or_eq_true,c.seedBit_iff,hold_iff]
  obtain s|⟨k,h,rfl⟩ := b
  · exact .inl s
  exact .inr ⟨k,_,c.tritBound (k/3),h,by rw [route,Nat.mul_one]⟩

end Rule30.Penta.Toll.Swift.Nine.Code
