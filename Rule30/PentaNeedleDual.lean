import Rule30.PentaBridgeFilm
import Rule30.CompassQueueFast
import Rule30.FlareInverterWest
import Rule30.FlarePinMovie

/-! Convert a packed two-input certificate to a pair of physical
open paths on one shared inverter. -/
namespace Rule30.Penta.Needle.Dual
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
variable {x : Bool → Row} {z : Bool → Nat} {t d : Nat} {a : Int}

structure Ready (x : Bool → Row) (t d : Nat) (a : Int) : Prop where
  prior : Pin.past (x false) (t+d) a=Pin.past (x true) (t+d) a
  gates : ∀b,∀u<d,run (x b) (t+u) (a+↑d-↑u-1)=false
  result : ∀b,run (x b) (t+d) a=b

theorem certified (h : ∀b,Top (x b) (a-↑(t+d)) (z b))
    (g : Bridge.check d (t+d) (z false) (z true)=true) : Ready x t d a := by
  have read (b : Bool) (u k : Nat) :
      run (x b) u (a-↑(t+d)+↑u+↑k)=(Ray.walk (z b) u).testBit k := by
    rw [show a-↑(t+d)+↑u+↑k=a-↑(t+d)+↑k+↑u by omega]
    exact (h b).run u k
  constructor
  · funext i
    have agree (k : Nat) (s : k<2) :
        run (x false) i.val (a-↑(t+d)+↑i.val+↑k)=
        run (x true) i.val (a-↑(t+d)+↑i.val+↑k) := by
      have y := congrArg (fun v : Nat => v.testBit k) (Bridge.pass g i.val i.isLt).1
      have f : (3:Nat).testBit k=true :=
        (show ∀j : Fin 2,(3:Nat).testBit j.val=true by decide) ⟨k,s⟩
      simp only [Nat.testBit_and,f,Bool.and_true] at y
      rw [read,read,y]
    have m := agree 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at m
    exact Prod.ext m (agree 1 (by decide))
  · intro b u l
    let k := 2*((t+d)-(t+u))-1
    have y := (Bridge.pass g (t+u) (by omega)).2 (by omega)
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at y
    rw [show a+↑d-↑u-1=a-↑(t+d)+↑(t+u)+↑k by unfold k;omega,read]
    cases b
    · exact y.1
    exact y.2
  intro b
  have u := read b (t+d) 0
  rw [Int.sub_add_cancel,Int.natCast_zero,Int.add_zero] at u
  rw [u]
  cases b
  · exact (Bridge.last g).1
  exact (Bridge.last g).2

theorem openPath (h : Ready x t d a) (b : Bool) :
    Pin.Passage.Open (Inverter.connect (x b) (t+d) a) t
      (Inverter.place (t+d)+↑d) (d+1) := by
  intro u l
  by_cases p : u=d
  · subst u
    rw [Int.add_sub_cancel]
    exact (Inverter.control ..).2
  rw [show Inverter.place (t+d)+↑d-↑u-1=a+↑d-↑u-1+Inverter.shift (t+d) a by
    unfold Inverter.shift;omega,Inverter.original _ _ _ _ _ (by omega)]
  exact h.gates b u (by omega)

end Rule30.Penta.Needle.Dual
