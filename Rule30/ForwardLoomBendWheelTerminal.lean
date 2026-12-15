import Rule30.ForwardLoomBendWheelInstall

/-! End a finite program by releasing the last pulse into an uninterrupted
Compass stock. The register still performs one last child read. Its
site-zero waveform then continues as a 101-clock forever. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open HiddenTile
open HiddenTile.Willow (Slot encode static route)
open HiddenTile.Ivy (Trigger low gate machine wave)
open HiddenTile.Fir (view)
open Two.Feedback.Five (Held)
open Rotor.Front.Pair.Compass (bit)

def rail := static Ivy.choose (Ivy.lift low)
def terminal := Twig.make id rail
def Terminal (x : Row) (i : Slot) := Held (machine x) terminal (encode i)

variable {x : Row} {i : Slot}

private theorem free (h : Held x rail (encode i)) : Trigger (Ivy.releaseAt x) i := by
  have q := route (f:=Ivy.choose) (y:=Ivy.lift low) h
  rw [Ivy.choose,Willow.unpack.encode] at q
  obtain ⟨a,b⟩ := Twig.entered (y:=Twig.warm 0 800 (view low 800)) q
  obtain ⟨u,z⟩ := Twig.lift a b
  rw [show (0:Int)-↑(800:Nat)= -800 by decide] at u z
  rw [←show 10*80=800 by decide,←Twig.after] at z
  rw [Ivy.primer]
  constructor
  · intro j l
    rw [view,u _ (by omega),view,show (800:Int)+(-800+j)=j by omega]
  intro k l
  rw [view,Int.zero_add]
  exact Strip.trim z (Ivy.warm i).1 (Ivy.warm i).2 k l

theorem Terminal.start (g : Terminal x i) : Twig.Turn (machine x) i id rail := g

theorem Terminal.exit (g : Terminal x i) : Trigger (view (run x gate) 14) i := by
  have e : Ivy.releaseAt (Twig.orbit (machine x) 1)=view (run x gate) 14 := by
    funext j
    rw [Ivy.releaseAt,Twig.orbit,Fir.view_run,←run_add,machine,Fir.view_run,
      Twig.duration,Twig.shift,gate]
    simp only [view]
    congr 1;omega
  rw [←e]
  exact free g.start.output

theorem Terminal.base (g : Terminal x i) (j : Int) (l : j≤1) :
    run x gate j=bit (17+j) := by
  have h := g.exit.1 (j-14) (by omega)
  rw [view,show (14:Int)+(j-14)=j by omega,low,if_pos (by omega),
    Rotor.Front.Pair.Compass.stock] at h
  exact h.trans (bit.same (by omega))

theorem Terminal.wave (g : Terminal x i) (t : Nat) : run x (gate+t) 0=Ivy.wave i t := by
  have e : run (view (run x gate) 14) t (-14)=run x (gate+t) 0 := by
    rw [Fir.view_run,←run_add,view,show (14:Int)+ -14=0 by decide]
  rw [←e]
  rcases Nat.lt_or_ge t 179 with a|a
  · exact g.exit.scan a
  exact g.exit.passed a

end Rule30.ForwardLoom.Bend.Wheel.Stop
