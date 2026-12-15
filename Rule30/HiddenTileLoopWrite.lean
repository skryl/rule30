import Rule30.HiddenTileLoopPeriod

/-! A one-cell change at time zero or at any later non-resetting
contact writes a bit into the recurring interface. The command
stream and its western period stay fixed. -/
namespace Rule30.HiddenTile.Loop
open Buffer (Command pass)
open Ruler (frame)

def probe (i : Nat) := 830*(i+1)
def site (i : Nat) := port i-119
def clear (x : Row) (i : Nat) := Register.set (run x (probe i)) (site i) false

variable {s : Program} {n k : Nat}

theorem cells (lt : k<n) (eq : atStep s n=atStep s k) (b : Bool) (i : Nat) :
    let x := (code s n).row [b]
    run x (probe i) (site i)=(carry s b i || (s i).data) ∧
      run x (probe i+48) (site i-17)=carry s b (i+1) := by
  dsimp only
  have f := (along lt eq b i).ready.live
  rw [←run_add,←run_add,show time i+782=probe i by unfold time probe;omega,
    show time i+830=probe i+48 by unfold time probe;omega] at f
  rw [carry,site,show port i-119-17=port i-136 by omega]
  rw [show atStep s i 0=s i by rfl] at f
  exact f

theorem restart (lt : k<n) (eq : atStep s n=atStep s k) (b : Bool) (i : Nat)
    (h : (s i).clear=false) (m : Nat) :
    State (atStep s (i+1+m)) (port (i+1+m)) (carry (atStep s (i+1)) false m)
      (run (clear ((code s n).row [b]) i) (48+830*m)) := by
  have f := (along lt eq b i).clear (by simpa [atStep])
  have g := f.along m
  rw [←run_add,Buffer.clearAt,←run_add,
    show time i+782=probe i by unfold time probe;omega,
    show port i-141-141*↑m=port (i+1+m) by unfold port;omega,
    ←succ,show atStep (atStep s (i+1)) m=atStep s (i+1+m) by
      funext q;unfold atStep;rw [←Nat.add_assoc]] at g
  unfold clear site
  exact g

def hold : Program := fun _ => pass
def memory := code hold 1

theorem stays (e : Bool) (n : Nat) : carry hold e n=e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [carry,ih];cases e <;> rfl

theorem input (i : Int) : memory.row [false] i≠memory.row [true] i ↔ i=5 := by
  unfold memory
  exact unique (s:=hold) (k:=0) (n:=1) (by decide) rfl i

theorem reads (b : Bool) (i : Nat) :
    run (memory.row [b]) (probe i) (site i)=b ∧
    run (memory.row [b]) (probe i+48) (site i-17)=b := by
  unfold memory
  have z := cells (s:=hold) (k:=0) (n:=1) (by decide) rfl b i
  dsimp only at z
  rw [stays,stays] at z
  rw [show (hold i).data=false by rfl,Bool.or_false] at z
  exact z

theorem written (b : Bool) (i m : Nat) :
    run (clear (memory.row [b]) i) (48+830*m) (site (i+m)-17)=false ∧
    run (clear (memory.row [b]) i) (830*(m+1)) (site (i+1+m))=false := by
  have z := restart (s:=hold) (k:=0) (n:=1) (by decide) rfl b i rfl m
  rw [show atStep hold (i+1)=hold by rfl,stays,show atStep hold (i+1+m)=hold by rfl] at z
  rw [←show memory=code hold 1 by rfl] at z
  constructor
  · have f := z.1.2
    rw [show Buffer.wait false=0 by decide,Ruler.origin] at f
    have p : Pace.Hot (run (clear (memory.row [b]) i) (48+830*m)) (port (i+1+m)) [] :=
      ⟨trivial,f⟩
    have q := p.word 5 (by decide)
    rwa [show port (i+1+m)+↑(5:Nat)=site (i+m)-17 by unfold site port;omega] at q
  have p := z.ready.live.1
  rw [←run_add,show 48+830*m+782=830*(m+1) by omega] at p
  rw [show (hold 0).data=false by rfl] at p
  unfold site; exact p

end Rule30.HiddenTile.Loop
