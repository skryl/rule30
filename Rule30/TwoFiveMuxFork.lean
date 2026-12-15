import Rule30.TwoFiveMuxTap
import Rule30.DoubleTapeRhythmFeedback

/-!
The two-cell interface permits a stronger comparison. At the
penultimate strobe the compiled tape actually agrees with the
periodic reference on every site from -19 upwards. This protects
the entire cone affected by the one-cell causal experiment.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Packet Routing.Op
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm

theorem overlap {x r y : Row}
    (h : LeftEq x (tape 1 y)) (e : Meter.Same x r) (c : Core r (-9)) :
    ∀ i : Int, -19≤i → x i=r i := by
  have p : LeftEq x (rewind (stop.load y)) := h
  have a := (readied safe p).1
  have b : cmd.Present r := by
    have low : Has r (-13) 4 3 := by
      intro i hi
      rw [c.1 _ (by omega)]
      have z : ∀ i : Fin 4, (3:Nat).testBit i.val=
          Rotor.Front.Pair.Compass.Queue.Flare.bit (56+(-13+↑i.val- -9)) := by decide +kernel
      exact z ⟨i,hi⟩
    have high : Has r (-9) 9 302 := fun i hi => (c.2 i hi).symm
    exact low.append high
  have f : Has (run x 11) (-8) 8 151 := (readied secure (advance p (leaves y))).1
  have g : Has (run r 11) (-8) 8 151 := by
    have w : Has (run r 11) (-9) (1+8) (Plan.Packed.join 1 1 0 151) :=
      fun i hi => (c.cycle.1.2 i hi).symm
    exact w.split.2
  have j : Pins (cmd.turn x) 6 (cmd.turn r) := by
    intro i lo hi
    have w := (f (i+6).toNat (by omega)).symm.trans (g _ (by omega))
    change run x 11 (i+11-13)=run r 11 (i+11-13)
    rwa [show -8+↑(i+6).toNat=i+11-13 by omega] at w
  intro i hi
  by_cases t : i<0
  · exact recover safe a b j i hi t
  exact e i (by omega)

def age (r : Row) : Nat := if state r (-9)%16=8 then 4 else 5
def adjust (x : Row) (t : Nat) := Recurrent.toggle (run x t) (4-t)
def fork (x : Row) (t : Nat) := run (adjust x t) (5-t)

theorem timing (r : Row) : 4≤age r ∧ age r≤5 := by
  unfold age
  split <;> omega

theorem branch_eq (r : Row) : fork r (age r)=Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.branch r (-9) := by
  unfold age Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.branch
  split <;> rfl

theorem compared {x r : Row} {t : Nat} (h : ∀ i : Int, -19≤i → x i=r i)
    (b : 4≤t ∧ t≤5) : ∀ i : Int, -14≤i → fork x t i=fork r t i := by
  intro i hi
  apply light_cone
  intro j lo _
  have a : run x t j=run r t j := light_cone (fun k low _ => h k (by omega))
  rw [adjust,adjust,Recurrent.toggle,Recurrent.toggle,a]

theorem low_same {x : Row} {t : Nat} (b : 4≤t ∧ t≤5) :
    ∀ i : Int, i< -1 → fork x t i=run x 5 i := by
  intro i hi
  have e : run x 5=run (run x t) (5-t) := by
    rw [←run_add,show t+(5-t)=5 by omega]
  rw [e]
  apply light_cone
  intro j _ hj
  exact if_neg (by omega : j≠4-(t:Int))

theorem causal {x y r : Row}
    (h : LeftEq x (tape 1 y)) (e : Meter.Same x r) (c : Core r (-9))
    (off : data r (-9)=false) :
    let z := fork x (age r)
    z (-1)=true ∧ LeftEq (stop.turn (run z 6)) y ∧ stop.turn (run z 6) 0=true := by
  have b := timing r
  have k := compared (overlap h e c) b
  rw [branch_eq] at k
  obtain ⟨hi,new,lo⟩ := c.redirect off
  have equal (i : Int) (f : -8≤i) :
      run (fork x (age r)) 6 i=run (Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.branch r (-9)) 6 i := by
    apply light_cone
    intro j a _
    exact k j (by omega)
  have left : LeftEq (run (fork x (age r)) 6) (stop.load y) := by
    have j : LeftEq (run x 11) (stop.load y) :=
      advance (y:=stop.load y) h (leaves y)
    intro i a
    rw [←j i a]
    by_cases g : i< -7
    · rw [show 11=5+6 by decide,run_add]
      apply light_cone
      intro u _ v
      exact low_same b u (by omega)
    rw [equal i (by omega)]
    have r₁ := new.2 (i+9).toNat (by omega)
    have r₂ := c.cycle.1.2 (i+9).toNat (by omega)
    have j := (r₁.trans r₂.symm)
    rw [show -9+↑(i+9).toNat=i by omega] at j
    exact j.trans (light_cone (fun u v _ => (overlap h e c u (by omega)).symm))
  refine ⟨(k (-1) (by decide)).trans hi,(readied secure left).2,?_⟩
  have m : run (run (fork x (age r)) 6) 6 (-2)=run (run (Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.branch r (-9)) 6) 6 (-2) := by
    apply light_cone
    intro j a _
    exact equal j (by omega)
  exact m.trans (new.write.2.2.trans (by rw [lo];rfl))

end Rule30.Two.Feedback.Five.Mux
