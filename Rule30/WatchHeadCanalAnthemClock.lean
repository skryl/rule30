import Rule30.WatchHeadCanalAnthem

/-! A period-two raw header and six moving observations on one
run. The two pairs at ticks 118 and 254 overlap on ray four. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)
open Flare.Focus.Path (state live)

variable (n : Nat) (a : Bool)

theorem topField : Fast.Top (board n a) (site n+1) (seed a) := upper _ _ _
theorem base : Lower (board n a) (site n) 0 := lower _ _ _
private theorem fixed : Ray.walk (seed a) 2 >>>50=seed a >>>50 := by
  cases a <;> decide +kernel

def sender : Clock where
  x := board n a
  d := site n+51
  P := 2
  E := Binary.age 0 [a]
  B := fun j => witness (site n) (site n+51) (2^(1+j))
  H := by
    have u := (topField n a).returns (k:=50) (fixed a)
    rwa [show site n+1+↑(50:Nat)=site n+51 by omega] at u
  L := by
    intro j
    have p := (base n a).changed (site n+51) (1+j)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loaded : Binary.Loaded (sender n a) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (seed a).testBit (50+i.val))=Fast.raw program := by
    cases a <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←topField n a]
  change board n a (site n+51+↑i.val)=_
  congr 1;omega

theorem atTap (j r : Nat) (h : Ray.walk (seed a>>>r) (2*2^j)=(seed a>>>r) ^^^ 1) :
    (sender n a).tap j=site n+1+↑r := (sender n a).locate ((topField n a).higher r) j h

theorem input : (sender n a).tap 1=site n+49 ∧ board n a ((sender n a).tap 1)=a := by
  rw [atTap n a 1 48 (by cases a <;> decide +kernel),topField n a]
  exact ⟨by omega,by cases a <;> decide +kernel⟩

theorem addresses :
    (sender n true).tap 2=site n+47 ∧ (sender n true).tap 3=site n+46 ∧
    (sender n true).tap 4=site n+40 ∧ (sender n true).tap 5=site n+38 := by
  rw [atTap n true 2 46 (by decide +kernel),atTap n true 3 45 (by decide +kernel),
    atTap n true 4 39 (by decide +kernel),atTap n true 5 37 (by decide +kernel)]
  omega

theorem output :
    let q := sender n true
    q.row 9 (q.tap 2)=true ∧
    q.row 59 (q.tap 3)=true ∧ q.row 59 (q.tap 4)=true ∧
    q.row 127 (q.tap 4)=true ∧ q.row 127 (q.tap 5)=true := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := addresses n
  rw [a,b,c,d]
  unfold Clock.row Ruler.frame
  simpa only [show (sender n true).x=board n true from rfl,
    show (sender n true).P*9=18 from rfl,show (↑(18:Nat):Int)=18 from rfl,
    show (sender n true).P*59=118 from rfl,show (↑(118:Nat):Int)=118 from rfl,
    show (sender n true).P*127=254 from rfl,show (↑(254:Nat):Int)=254 from rfl,
    show site n+47+18=site n+65 by omega,
    show site n+46+118=site n+164 by omega,
    show site n+40+118=site n+158 by omega,
    show site n+40+254=site n+294 by omega,
    show site n+38+254=site n+292 by omega] using written n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
