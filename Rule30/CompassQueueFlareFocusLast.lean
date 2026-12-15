import Rule30.CompassQueueFlareFocusLastSource

/-! One schedule for the two tapes. The real Queue reads the bit
on the moving promotion tap. The rows at that time differ in just
that cell. The stationary detector gives the eventual verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Last
open Nor (program target Active Writes)
open Near (seed period)
open CTS (next)
open Prefix (alarm)

def code := Focus.code seed program 42 (fun w => w.length-1)
def time (m : Nat) := tick seed program (stem m) 1
def place (m : Nat) := pin seed program (stem m) 1
def siteTime (m : Nat) := duration program (stem m) 1
def observer (m : Nat) (b : Bool) := reader program (stem m) [b] period

theorem installed (m : Nat) (b : Bool) :
    code.row (input m b)=test seed program (stem m) [b] :=
  compiled seed program 42 Near.origin (fun w => w.length-1) (stem m) [b] (by simp)

theorem size (m : Nat) (b : Bool) :
    (code.data (input m b)).length=width seed program 42 (stem m) 1 := by
  simp [code,Focus.code,input]

theorem armed (m : Nat) (b : Bool) :
    Key.Open (run (code.row (input m b)) (time m)) (station (time m))
      (sense seed (address (stem m))) := by
  rw [installed]
  exact opens seed program (stem m) [b]

theorem noEarlier (m : Nat) (b : Bool) (t : Nat) (l : t<time m) :
    ¬alarm.fires (run (code.row (input m b)) t) ∧
      ¬Key.event (run (code.row (input m b)) t) := by
  rw [installed]
  exact prior seed program (stem m) [b] _ l

theorem exchange (m : Nat) :
    Copy.flip (run (code.row (input m false)) (time m)) (place m)=
      run (code.row (input m true)) (time m) := by
  rw [installed,installed]
  exact single seed program (stem m) []

theorem observed (m : Nat) (b : Bool) :
    let c := observer m b
    let s := state m b (stem m).length
    let j := address (stem m)
    let n := siteTime m
    let x := code.row (input m b)
    c.Loaded program ∧ c.State s n ∧ c.parse (c.row n) j s.tape=true ∧
    c.tap (j+1)+↑(time m)=place m ∧
    (rings x ↔ c.Mark 4 1 (c.row n)) ∧
    (run x (time m) (place m)=sense seed j ↔ b=true) := by
  have h := atHead (stem m) [b] period (d:=target) (Full.qualified m true)
  dsimp only at h ⊢
  rw [installed]
  refine ⟨configured _ _ _ period Near.loaded,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  exact (physical seed program (stem m) [b]).trans (by simp)

theorem priorWrite (m : Nat) (b : Bool) (i : Nat) (l : i≤m) :
    let c := observer m b
    let u := 4*i+6
    let s := state m b u
    let x := code.row (input m b)
    Writes s ∧ ∃ n<siteTime m,
      c.State s n ∧ c.parse (c.row n) (3*u) s.tape=true ∧
      (¬alarm.fires (run x (2*n)) ∧ ¬Key.event (run x (2*n))) ∧
      ∃ t,0<t ∧ n+t≤siteTime m ∧
        (∀ d,c.RawMove [0,0,4,1] (c.row n) d ↔ d=t) ∧ c.State (next s) (n+t) := by
  dsimp only
  rw [installed]
  exact ⟨priorWrites m b i l,follows program (stem m) [b] period Near.loaded (4*i+6)
    (by rw [length,Nor.depth];omega)⟩

theorem continued (m i : Nat) :
    let c := observer m false
    let u := (stem m).length+(4*i+1)
    let s := state m false u
    Writes s ∧ ∃ n≥siteTime m+(4*i+1),c.State s n ∧ ¬c.Mark 4 1 (c.row n) ∧
      ∃ t,0<t ∧ c.RawMove [0,0,4,1] (c.row n) t ∧ c.State (next s) (n+t) := by
  let c := observer m false
  have a := observed m false
  have g (u : Nat) : ∃ n≥siteTime m+u,c.State (state m false ((stem m).length+u)) n := by
    induction u with
    | zero => exact ⟨siteTime m,by omega,a.2.1⟩
    | succ u ih =>
      obtain ⟨n,l,r⟩ := ih
      obtain ⟨p,q⟩ := c.rawTransition a.1 r
      obtain ⟨t,v⟩ := p.mpr (endless m _).1
      have z := q t v
      rw [state,Nor.atStep,←Nat.add_assoc (stem m).length,Nor.oneMore]
      exact ⟨n+t,by omega,z.2⟩
  obtain ⟨n,l,r⟩ := g (4*i+1)
  obtain ⟨p,q⟩ := c.rawTransition a.1 r
  obtain ⟨t,v⟩ := p.mpr (endless m _).1
  exact ⟨recurrent m i,n,l,r,fun f => (endless m _).2 ((c.mark (p:=target) r).mpr f),
    t,(q t v).1,v,(q t v).2⟩

theorem earliest (m : Nat) :
    first (code.row (input m true)) (315+209*time m) := by
  rw [installed]
  exact arrive seed program (stem m) [true] rfl

theorem silent (m : Nat) : ¬rings (code.row (input m false)) := by
  rw [installed,verdict]
  simp

theorem correct (m : Nat) (b : Bool) :
    Halts next target.marked (Nor.start (input m b)) ↔ alarm.eventually (code.row (input m b)) := by
  rw [Prefix.hears]
  cases b
  · exact iff_of_false (fun ⟨i,v⟩ => (endless m i).2 v) (silent m)
  apply iff_of_true _ (earliest m).rings
  refine ⟨(stem m).length,?_⟩
  change target.marked (state m true (stem m).length)
  rw [promoted]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Last
