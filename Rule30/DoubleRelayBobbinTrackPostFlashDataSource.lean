import Rule30.DoubleRelayBobbinTrackPostFlashData

/-! The original four letters have all been consumed by visit 4.
Each of the two output letters then reaches the moving physical head.
The statement about the source applies only to the ordinary trajectory. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
open Flare.Focus.Path (state live)
set_option Elab.async false
set_option maxRecDepth 4096

variable (a b : Bool)

def tape (k : Nat) := (state program (input a b) k).tape
def date (k : Nat) := Binary.elapsed program (input a b) k

theorem generated :
    tape a b 2=[b,!b,a] ∧ tape a b 4=[a,b] ∧
    tape a b 5=b::(if a then [true] else []) :=
  by cases a <;> cases b <;> decide +kernel

theorem dates : date a b 4=tickA a b ∧ date a b 5=tickB a b :=
  by cases a <;> cases b <;> decide +kernel

theorem ongoing : live program (input a b) 6 := by
  have h : ∀i : Fin 6,tape a b i.val≠[] := by cases a <;> cases b <;> decide +kernel
  exact fun i l => h ⟨i,l⟩

/-- Every displayed command is the unique duration allowed by the
moving parser and reaches the actual next tape. -/
theorem visits {k : Nat} (h : k<6) :
    let t := date a b k
    let c := clock a b
    let s := state program (input a b) k
    Binary.State c s t ∧ Binary.parse c 2 (c.row t) k s.tape=true ∧
      ∃d,0<d ∧ (∀j,Binary.Move c (Fast.shape program) (c.row t) j ↔ j=d) ∧
        t+d=date a b (k+1) ∧ Binary.State c (CTS.next s) (t+d) :=
  Binary.move (loaded a b) rfl (fun j l => ongoing a b j (by omega))

theorem reads :
    Binary.parse (clock a b) 2 ((clock a b).row (tickA a b)) 4 [a,b]=true ∧
    Binary.parse (clock a b) 2 ((clock a b).row (tickB a b)) 5
      (b::(if a then [true] else []))=true := by
  have x := (visits a b (k:=4) (by decide)).2.1
  have y := (visits a b (k:=5) (by decide)).2.1
  rw [←tape,(generated a b).2.1,(dates a b).1] at x
  rw [←tape,(generated a b).2.2,(dates a b).2] at y
  exact ⟨x,y⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
