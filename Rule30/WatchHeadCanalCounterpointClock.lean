import Rule30.WatchHeadCanalCounterpointLater

/-! Clock calibration for the literal two-bit input and three raw
program bits. The sites of the two input taps never depend on data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)

def program : CTS.Program :=
  ⟨3,by decide,fun i => if i.val=0 then [false,true] else if i.val=1 then [true] else []⟩
def target : Plan.Target :=
  ⟨program,⟨2,by change 2<3;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [false,true] else if i.val=1 then [true] else []).length≤2
    split
    · decide
    split <;> decide⟩

variable (n : Nat) (a b : Bool)

theorem top : Fast.Top (board n a b) (site n+1) (seed a b) := upper _ _ _
theorem low : Lower (board n a b) (site n) 0 := lower _ _ _
private theorem fixed : Ray.walk (seed a b) 2 >>>3934=seed a b >>>3934 := by
  cases a <;> cases b <;> decide +kernel

def sender : Clock where
  x := board n a b
  d := site n+3935
  P := 2
  E := Binary.age 0 [a,b]
  B := fun j => witness (site n) (site n+3935) (2^(1+j))
  H := by
    have u := (top n a b).returns (k:=3934) (fixed a b)
    rwa [show site n+1+↑(3934:Nat)=site n+3935 by omega] at u
  L := by
    intro j
    have p := (low n a b).changed (site n+3935) (1+j)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loaded : Binary.Loaded (sender n a b) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (seed a b).testBit (3934+i.val))=Fast.raw program := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←top n a b]
  change board n a b (site n+3935+↑i.val)=_
  congr 1;omega

theorem atTap (j r : Nat) (h : Ray.walk (seed a b>>>r) (2*2^j)=(seed a b>>>r) ^^^ 1) :
    (sender n a b).tap j=site n+1+↑r := (sender n a b).locate ((top n a b).higher r) j h

theorem pins :
    (sender n a b).tap 1=site n+3931 ∧ (sender n a b).tap 2=site n+3929 ∧
    board n a b (site n+3931)=a ∧ board n a b (site n+3929)=b := by
  rw [atTap n a b 1 3930 (by cases a <;> cases b <;> decide +kernel),
    atTap n a b 2 3928 (by cases a <;> cases b <;> decide +kernel),
    show site n+3931=site n+1+↑(3930:Nat) by omega,
    show site n+3929=site n+1+↑(3928:Nat) by omega,top,top]
  exact ⟨rfl,rfl,by cases a <;> cases b <;> decide +kernel⟩

theorem independent :
    flip (board n a b) (site n+3931)=board n (!a) b ∧
    flip (board n a b) (site n+3929)=board n a (!b) := by
  have f : seed a b ^^^2^3930=seed (!a) b := by cases a <;> cases b <;> decide +kernel
  have g : seed a b ^^^2^3928=seed a (!b) := by cases a <;> cases b <;> decide +kernel
  unfold board
  rw [show site n+3931=site n+1+↑(3930:Nat) by omega,
    show site n+3929=site n+1+↑(3928:Nat) by omega,complement,complement,f,g]
  exact ⟨rfl,rfl⟩

theorem third : (sender n a b).tap 3=site n+3928 := by
  rw [atTap n a b 3 3927 (by cases a <;> cases b <;> decide +kernel)]
  omega

theorem laterSites :
    (sender n true false).tap 4=site n+3921 ∧
    (sender n true false).tap 5=site n+3920 ∧ (sender n true false).tap 6=site n+3918 := by
  rw [atTap n true false 4 3920 (by decide +kernel),
    atTap n true false 5 3919 (by decide +kernel),atTap n true false 6 3917 (by decide +kernel)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
