import Rule30.WatchHeadCanalEncoreClock

/-! The complete path through generation, mark, skip and copy
is legal on the original two-entry clock as well. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Flare.Focus.Path (state live)

private theorem active : Flare.Focus.Path.live program [true] 4 := by
  intro i h
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  all_goals exact List.cons_ne_nil _ _

theorem dates :
    Binary.elapsed program [true] 0=0 ∧
    Binary.elapsed program [true] 1=9 ∧
    Binary.elapsed program [true] 2=179 ∧
    Binary.elapsed program [true] 3=191 ∧
    Binary.elapsed program [true] 4=2887 ∧
    (state program [true] 1).tape=[true] ∧
    (state program [true] 2).tape=Siren.flag ∧
    (state program [true] 3).tape=[true,true,false] ∧
    (state program [true] 4).tape=[true,false]++Siren.flag := by
  decide +kernel

variable (m : Bool)

private theorem exactMove (k : Nat) (l : k<4) :
    let c := sender m true
    let i := Binary.elapsed program [true] k
    let j := Binary.elapsed program [true] (k+1)
    (∀d,Binary.Move c [1,4] (c.row i) d ↔ i+d=j) := by
  obtain ⟨_,_,t,_,g,h,_⟩ := Binary.move (loaded m true) rfl
    (i:=k) (fun i h => active i (by omega))
  intro c i j d
  exact (g d).trans (by dsimp [i,j];omega)

theorem launches :
    let c := sender m true
    (∀d,Binary.Move c [1,4] (c.row 0) d ↔ d=9) ∧
    (∀d,Binary.Move c [1,4] (c.row 9) d ↔ d=170) ∧
    (∀d,Binary.Move c [1,4] (c.row 179) d ↔ d=12) ∧
    (∀d,Binary.Move c [1,4] (c.row 191) d ↔ d=2696) ∧
    Binary.parse c 5 (c.row 9) 1 [true]=true ∧
    Binary.parse c 5 (c.row 179) 2 Siren.flag=true ∧
    Binary.parse c 5 (c.row 191) 3 [true,true,false]=true ∧
    Binary.parse c 5 (c.row 2887) 4 ([true,false]++Siren.flag)=true := by
  have r (k : Nat) (l : k≤4) : Binary.parse (sender m true) 5
      ((sender m true).row (Binary.elapsed program [true] k)) k
      (state program [true] k).tape=true := by
    obtain ⟨_,a,b⟩ := Binary.reaches (c:=sender m true) rfl
      (k:=k) (p:=program) (w:=[true]) (fun i h => active i (by omega))
    exact (Binary.parsed _ a b ..).mpr ⟨rfl,rfl⟩
  have a := exactMove m 0 (by decide)
  have b := exactMove m 1 (by decide)
  have c := exactMove m 2 (by decide)
  have d := exactMove m 3 (by decide)
  obtain ⟨e,f,g,h,i,_⟩ := dates
  simp only [e,f,g,h,i] at a b c d
  exact ⟨fun j => (a j).trans (by omega),fun j => (b j).trans (by omega),
    fun j => (c j).trans (by omega),fun j => (d j).trans (by omega),
    r 1 (by decide),r 2 (by decide),r 3 (by decide),r 4 (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
