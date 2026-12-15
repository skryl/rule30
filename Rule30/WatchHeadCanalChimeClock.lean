import Rule30.WatchHeadCanalChime

/-! Raw Queue sender. The loaded four-bit word at sites 39..42 is
the entire nonempty table entry. The four physical outputs of
that command use the actual next four data rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)
open Flare.Focus.Path (state live)

variable (n : Nat) (a : Bool)

theorem topField : Fast.Top (board n a) (site n+1) (seed a) := upper _ _ _
theorem base : Lower (board n a) (site n) 0 := lower _ _ _
private theorem fixed : Ray.walk (seed a) 2 >>>38=seed a >>>38 := by
  cases a <;> decide +kernel

def sender : Clock where
  x := board n a
  d := site n+39
  P := 2
  E := Binary.age 0 [a]
  B := fun j => witness (site n) (site n+39) (2^(1+j))
  H := by
    have u := (topField n a).returns (k:=38) (fixed a)
    rwa [show site n+1+↑(38:Nat)=site n+39 by omega] at u
  L := by
    intro j
    have p := (base n a).changed (site n+39) (1+j)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loaded : Binary.Loaded (sender n a) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (seed a).testBit (38+i.val))=Fast.raw program := by
    cases a <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←topField n a]
  change board n a (site n+39+↑i.val)=_
  congr 1;omega

theorem atTap (j r : Nat) (h : Ray.walk (seed a>>>r) (2*2^j)=(seed a>>>r) ^^^ 1) :
    (sender n a).tap j=site n+1+↑r := (sender n a).locate ((topField n a).higher r) j h

theorem input : (sender n a).tap 1=site n+33 ∧ board n a ((sender n a).tap 1)=a := by
  rw [atTap n a 1 32 (by cases a <;> decide +kernel),topField n a]
  exact ⟨by omega,by cases a <;> decide +kernel⟩

theorem addresses :
    (sender n true).tap 2=site n+31 ∧ (sender n true).tap 3=site n+30 ∧
    (sender n true).tap 4=site n+28 ∧ (sender n true).tap 5=site n+25 := by
  rw [atTap n true 2 30 (by decide +kernel),atTap n true 3 29 (by decide +kernel),
    atTap n true 4 27 (by decide +kernel),atTap n true 5 24 (by decide +kernel)]
  omega

theorem output :
    let q := sender n true
    (q.row 85 (q.tap 2),q.row 85 (q.tap 3),q.row 85 (q.tap 4),q.row 85 (q.tap 5))=key := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := addresses n
  rw [a,b,c,d]
  unfold Clock.row Ruler.frame
  simpa only [show (sender n true).x=board n true from rfl,
    show (sender n true).P*85=170 from rfl,show (↑(170:Nat) : Int)=170 from rfl,
    show site n+31+170=site n+201 by omega,show site n+30+170=site n+200 by omega,
    show site n+28+170=site n+198 by omega,show site n+25+170=site n+195 by omega]
    using written n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
