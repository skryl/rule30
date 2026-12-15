import Rule30.CompassBellCrestBorrowToken

/-!
Group each source pass into consecutive intervals of 18 commands.
Every interval will be one physical Buffer operation. Only the
last interval of a pass depends on a digit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open Pulse (Word)

def span (h i : Nat) := 2*(3^(h-i)+2*2^h+2^i)
def total (h : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total h i+span h i

def page (a : Input) (i : Nat) := tape (a.h-i) (walk i a.data) (expand i [true])
def begin (a : Input) (i : Nat) := 18*total a.h i
def visit (a : Input) (i : Nat) := begin a i+offset a i

variable {a : Input} {i j h : Nat}

theorem spanPos (h i : Nat) : 2≤span h i := by
  unfold span
  have := Nat.two_pow_pos i
  have := Nat.pow_pos (show 0<3 by decide) (n:=h-i)
  omega

theorem more (h : Nat) (l : i≤j) : total h i≤total h j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with m|rfl
    · have := ih (by omega)
      rw [total];omega
    exact Nat.le_refl _

theorem budget (l : i≤h) :
    epoch h=18*total h i+cap (h-i) (2*2^h) (2^i) := by
  induction i with
  | zero => simp [total,epoch,Split.Input.fuel]
  | succ i ih =>
    specialize ih (by omega)
    rw [show h-i=h-(i+1)+1 by omega,cap] at ih
    rw [total,span,show h-i=h-(i+1)+1 by omega,show 2^(i+1)=2*2^i from Nat.pow_succ']
    omega

theorem date (a : Input) : a.checkAt=begin a a.h+15 := by
  have q := budget (Nat.le_refl a.h)
  rw [Nat.sub_self,cap] at q
  exact q

theorem expandStep (i : Nat) (w : Word) : expand (i+1) w=grow (expand i w) := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih => rw [expand,ih];rfl

theorem sameSize (a : Input) (i : Nat) : (walk i a.data).length=2*2^a.h := by
  induction i with
  | zero => exact a.span
  | succ i ih => rw [advance,length,ih]

theorem generation (l : i≤a.h) : Trip a.seed (begin a i) (page a i) := by
  induction i with
  | zero => exact ⟨rfl,fun j u => by change j<0 at u;omega⟩
  | succ i ih =>
    have p := ih (by omega)
    have w : Block start start (page a i) (page a (i+1)) := by
      rw [page,page,advance,expandStep,show a.h-i=a.h-(i+1)+1 by omega]
      exact moves _ _ _
    have u := p.join (trip w)
    have k : begin a i+(page a i).length=begin a (i+1) := by
      rw [page,tapeLength,sameSize,expanded,show [true].length=1 from rfl,
        Nat.mul_one,begin,begin,total,span]
      omega
    rwa [k] at u

theorem reads (l : i≤a.h) : (a.atStep (visit a i)).tape.head?=some (carry a i) := by
  have p := generation l
  rw [Input.atStep,visit,p.later]
  exact consumed _ _ _ (token a i _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
