import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTimerGate

/-! The timer is mounted on the eastern end of a growing register.
Even if the packet and the updated target are discarded, the middle
interval alone distinguishes all payloads of the given initial length. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer

def start (e d : Bool) (v : Word) (u : State) := system e d (v++u.word)

def origin (v : Word) : Int := 12+↑v.length

def width (v : Word) (m : Nat) := v.length+384*m

def west (m : Nat) : Int := -(128*↑m)+11

theorem initial (e d : Bool) (v : Word) (u : State) :
    installed (start e d v u) (origin v) u := by
  intro j
  have g := physicalStore e d (v++u.word) 0 (v.length+j)
  rw [store,show placeAt 0+11+↑(v.length+j:Nat)=origin v-1+↑j by unfold origin placeAt;omega,
    ←bit_drop,List.drop_left] at g
  exact g

theorem controller (e d : Bool) (v : Word) (u : State) (m : Nat) :
    installed (Rule30.run (start e d v u) (256*m)) (origin v+256*↑m) (u.series m) :=
  repeated (initial e d v u) m

theorem interval (v : Word) (m : Nat) :
    west m+↑(width v m)=origin v+256*↑m-1 := by
  unfold west width origin
  omega

theorem storage (e d : Bool) (v : Word) (u : State) (m : Nat) :
    channel (Rule30.run (start e d v u) (256*m)) (west m)
      (store e d (v++u.word) (32*m)) := by
  intro j
  have g := physicalStore e d (v++u.word) (32*m) j
  rw [show 8*(32*m)=256*m by omega,show placeAt (32*m)+11=west m
    by unfold placeAt west;omega] at g
  exact g

theorem retained (e d : Bool) (v w : Word) (u : State) (m : Nat)
    (l : v.length=w.length)
    (same : ∀j : Nat,j<width v m →
      Rule30.run (start e d v u) (256*m) (west m+↑j)=
      Rule30.run (start e d w u) (256*m) (west m+↑j)) : v=w := by
  have f : v++u.word=w++u.word := by
    apply distinctStore e d _ _ (32*m) (by simp [l])
    intro j _
    rw [show 8*(32*m)=256*m by omega,show placeAt (32*m)+11=west m
      by unfold placeAt west;omega]
    by_cases h : j<width v m
    · exact same j h
    have g := controller e d v u m (j-width v m)
    have a := controller e d w u m (j-width v m)
    rw [show origin w=origin v by unfold origin;rw [l]] at a
    rw [show origin v+256*↑m-1+↑(j-width v m:Nat)=west m+↑j
      by have := interval v m;omega] at g a
    exact g.trans a.symm
  simpa using f

theorem session (e d : Bool) (v : Word) (u : State) (g : u.hold=false) (m : Nat) :
    let x := Rule30.run (start e d v u) (256*m)
    let j := west m+↑(width v m)
    let a := Rule30.run x 4 (j+5)
    let b := x j
    let y := Rule30.run x 256
    y (j+256)=(b ^^ !a) ∧ y (j+257)=a ∧ y (j+259)=Rule30.run x 9 (j+12) := by
  have f := (cycle (initial e d v u) g m).2.2
  dsimp only
  rw [interval,show origin v+256*↑m-1+5=origin v+256*↑m+4 by omega,
    show origin v+256*↑m-1+256=origin v+256*↑m+255 by omega,
    show origin v+256*↑m-1+257=origin v+256*↑m+256 by omega,
    show origin v+256*↑m-1+259=origin v+256*↑m+258 by omega,
    show origin v+256*↑m-1+12=origin v+256*↑m+11 by omega]
  exact f

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer
