import Rule30.HiddenTileLoopReplay

/-! One fixed supply generates, propagates and kills a bit over
and over. A separate one-cell test can disturb any chosen round.
The next Generate restores the bit at its original appointment. -/
namespace Rule30.HiddenTile.Loop
open Buffer (Command gen pass)

def drum : Program := fun n =>
  if n%3=0 then gen else if n%3=1 then pass else ⟨false,true⟩

def cycle := code drum 3

theorem repeated (m : Nat) : atStep drum (3*m)=drum := by
  funext i
  unfold atStep drum
  rw [show (3*m+i)%3=i%3 by omega]

theorem periodic : atStep drum 3=atStep drum 0 := by
  rw [atZero]
  exact repeated 1

theorem stage (m : Nat) :
    drum (3*m)=gen ∧ drum (3*m+1)=pass ∧ drum (3*m+2)=⟨false,true⟩ := by
  unfold drum
  rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)]
  exact ⟨rfl,rfl,rfl⟩

theorem pattern (m : Nat) :
    carry drum false (3*m)=false ∧ carry drum false (3*m+1)=true ∧
      carry drum false (3*m+2)=true := by
  have c : carry drum false (3*m)=false := by
    cases m with
    | zero => rfl
    | succ n =>
      rw [show 3*(n+1)=3*n+2+1 by omega,carry,(stage n).2.2]
      rfl
  have p : carry drum false (3*m+1)=true := by
    rw [carry,c,(stage m).1]
    rfl
  refine ⟨c,p,?_⟩
  rw [show 3*m+2=3*m+1+1 by omega,carry,p,(stage m).2.1]
  rfl

def out (x : Row) (i : Nat) := run x (probe i+48) (site i-17)

theorem output (i : Nat) : out (cycle.row [false]) i=carry drum false (i+1) :=
  (cells (by decide) periodic false i).2

theorem cycles (m : Nat) :
    let x := cycle.row [false]
    out x (3*m)=true ∧ out x (3*m+1)=true ∧ out x (3*m+2)=false := by
  dsimp only
  rw [output,output,output,show 3*m+2+1=3*(m+1) by omega]
  exact ⟨(pattern m).2.1,(pattern m).2.2,(pattern (m+1)).1⟩

theorem regrowth (m : Nat) :
    let y := clear (cycle.row [false]) (3*m)
    run y 48 (site (3*m)-17)=false ∧
    run y (48+830) (site (3*m+1)-17)=false ∧
    run y (48+830*3) (site (3*m+3)-17)=true := by
  have p := restart (by decide) periodic false (3*m)
    (by rw [(stage m).1];rfl) 0
  rw [carry,show 48+830*0=48 by decide,←show cycle=code drum 3 by rfl] at p
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have u := p.1.2
    rw [show Buffer.wait false=0 by decide,Ruler.origin] at u
    have h : Pace.Hot (run (clear (cycle.row [false]) (3*m)) 48) (port (3*m+1+0)) [] :=
      ⟨trivial,u⟩
    have z := h.word 5 (by decide)
    rwa [show port (3*m+1+0)+↑(5:Nat)=site (3*m)-17 by unfold site port;omega] at z
  · have z := p.ready.live.2
    rw [←run_add,show atStep drum (3*m+1+0) 0=pass from (stage m).2.1,
      show port (3*m+1+0)-136=site (3*m+1)-17 by unfold site port;omega] at z
    exact z
  have z := (p.along 2).ready.live.2
  rw [←run_add,←run_add,show 48+830*2+830=48+830*3 by decide,
    show atStep (atStep drum (3*m+1+0)) 2 0=gen by
      unfold atStep;rw [show 3*m+1+0+(2+0)=3*(m+1) by omega,(stage _).1],
    show port (3*m+1+0)-141*↑(2:Nat)-136=site (3*m+3)-17 by unfold site port;omega] at z
  have f (b : Bool) : gen.next b=true := by cases b <;> rfl
  rw [f] at z
  exact z

end Rule30.HiddenTile.Loop
