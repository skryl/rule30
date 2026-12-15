import Rule30.WatchHeadCanalDockSeedRun

/-! On any suffix v, writing the 1 or supplying it as the last
input bit leads to the same complete physical state at the first
trial. A short counterexample bounds the scope of this installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Compass.Pulse (Word)
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

theorem aim (a : Bool) (v : Word) :
    displacement (a::v)=↑(2*launch 3 (tape a v):Nat)-80 := by
  have p := alignment a v
  rw [pivot] at p
  rw [←join]
  omega

theorem merge (v : Word) :
    run (board (true::v)) (2*first true v)=
      run (board (false::(v++[true]))) 6 := by
  have e : 6=2*first false (v++[true]) := rfl
  rw [forward,e,forward,join,join,aim,aim,
    show tape true v=tape false (v++[true]) by simp [tape]]

theorem identical (v : Word) (t : Nat) :
    run (board (true::v)) (2*first true v+t)=
      run (board (false::(v++[true]))) (6+t) := by
  rw [run_add,run_add,merge]

theorem combined (v : Word) :
    detector.eventually (board (true::v)) ↔ detector.eventually (board (false::(v++[true]))) := by
  constructor
  · rintro ⟨t,h⟩
    by_cases f : t<2*first true v
    · exact False.elim ((earlier true v _ f).1 h)
    rw [show t=2*first true v+(t-2*first true v) by omega,identical] at h
    exact ⟨_,h⟩
  rintro ⟨t,h⟩
  by_cases f : t<6
  · exact False.elim ((earlier false (v++[true]) _ f).1 h)
  rw [show t=6+(t-6) by omega,←identical] at h
  exact ⟨_,h⟩

theorem supplied :
    let y := board [false,false,true]
    (∀ t<6326, ¬detector.fires (run y t)) ∧ detector.fires (run y 6326) ∧
    run y 54=run live.x 818 ∧ suppressed (flip (run y 54) 32) 6272 := by
  intro y
  have e (t : Nat) : run live.x (770+t)=run y (6+t) := by
    rw [row]
    exact identical [false] _
  have a := e 48
  have b := e 6320
  have g : run y 54=run live.x 818 := a.symm
  refine ⟨?_,by rw [show run y 6326=run live.x 7090 from b.symm];exact arrival10.2.1,
    g,by rw [g];exact removeParent⟩
  intro i h
  by_cases q : i<6
  · exact (earlier false [false,true] i q).1
  rw [show i=6+(i-6) by omega,←e]
  exact arrival10.1 _ (by omega)

private def sample := Ray.walk seed (age [false,false,false]) >>> 5383

private theorem blocked : Top (board [false,false,false]) (-1022) sample := by
  have p := (top.run (age [false,false,false])).higher 5383
  intro i
  have q := p i
  rw [Ruler.frame] at q
  rw [board,slide,show (-1022:Int)+↑i+displacement [false,false,false]=
    -6479+↑(5383:Nat)+↑i+↑(age [false,false,false]) by
    rw [show displacement [false,false,false]=512 by decide +kernel,
      show age [false,false,false]=586 by decide +kernel];omega]
  exact q

set_option maxRecDepth 6000 in
theorem extra :
    (∀ i<1022, ¬detector.fires (run (board [false,false,false]) i)) ∧
    detector.fires (run (board [false,false,false]) 1022) := by
  have h : Top (board [false,false,false]) (-↑(1022:Nat)) sample := blocked
  exact ⟨prior h (by decide +kernel),heard (finish h) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
