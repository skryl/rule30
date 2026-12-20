import Rule30.TrackSpoolQuotientDelayOrderDecode
import Rule30.LampStopOctaveTimeout

/-!
An alternate western consumer for the same ordered representation.
At one common date and site it physically tests whether the generated
queue is empty and launches the next stream of commands. This test
consumes the delay.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Order.Clear
open LampStop.Octave
open HiddenFollow.Phase
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
open Wander (Cmd Live)

def stop (u : List Cmd) :=
  Tally.patch (fun i => decide (i%2=0)) 0 31 (Wander.code u++[.sample])
def seam (v : Code) : Int := 1194-↑(age v)
def prep (v : Code) (u : List Cmd) :=
  Timeout.west (seam v) 24 (age v) (stop u)
def board (v : Code) (u : List Cmd) := signal (prep v u) (seam v) v
def date (v : Code) := age v+1371
def test (v : Code) := decide (bound v=sum v)

theorem active (v : Code) (u : List Cmd) :
    Live (run (board v u) (date v)) 177 (test v) u := by
  have a := Delay.arrives (prep v u) (seam v) v
  rw [show 3060*(bound v-sum v)=34*(90*(bound v-sum v)) by omega] at a
  obtain ⟨c,d⟩ := Timeout.convert (y:=stop u) (Delay.left _ _ _) a
  rw [show seam v+↑(age v)-1194=0 by unfold seam;omega] at c d
  have h : Tally.Placed (run (board v u) (age v)) 0 31 (Wander.code u++[.sample]) :=
    (Tally.installed (fun i => decide (i%2=0)) _ _ _).congr (fun i l => (d i l).symm)
  have e := (Wander.enter h c).physical
  have l := fit v
  by_cases f : 90*(bound v-sum v)=0
  · rw [if_pos f,if_pos f] at e
    rw [test,decide_eq_true (by omega),date,run_add]
    exact e
  rw [if_neg f,if_neg f] at e
  rw [test,decide_eq_false (by omega),date,run_add]
  exact e

theorem use (v : Code) (u w : List Cmd) :
    let x := board v (u++w)
    let t := Wander.time (test v) u
    run x (date v) 696=test v ∧
      Live (run x (date v+t)) (177-↑(Wander.space u)+↑t) (Wander.value (test v) u) w ∧
      ∀b : Bool,Live (run (put (run x (date v)) 696 b) (Wander.time b u))
        (177-↑(Wander.space u)+↑(Wander.time b u)) (Wander.value b u) w := by
  have e := active v (u++w)
  have f := (e.go (u:=u)).physical
  rw [←run_add] at f
  exact ⟨e.1.raw,f,fun b => ((e.write b).go (u:=u)).physical⟩

theorem empty (p : CTS.Program) (i : Fin p.size) (w : Word) (u : List Cmd) :
    let v := data p i w
    run (board v u) (date v) 696=true ↔ CTS.halted (Tag.state p i w) := by
  have e := (active (data p i w) u).1.raw
  dsimp only
  change run _ _ 696=_ at e
  rw [e,test,decide_eq_true_eq,←zero,pending,lane]
  have c := (flip (data p i w)).2.1
  omega

theorem exterior (v : Code) (u : List Cmd) :
    Past (board v u) (-↑(Wander.space u)-1194-4*↑(age v)) ∧
    ∀i,top (seam v) v+2521≤i → board v u i=false := by
  have a : Past (stop u) (-↑(Wander.space u)-1194) := by
    intro i l
    rw [stop,Tally.untouched _ _ _ _ _ (.inl (by rw [(Wander.sizes _).2.2];omega))]
  have b := Timeout.background (T:=age v) (j:=seam v) a (by unfold seam;omega) false 24
  refine ⟨?_,Delay.right _ _ _⟩
  intro i l
  exact (Delay.left _ _ _ _ (by unfold seam;omega)).trans (b i l)

end Rule30.TrackSpool.Quotient.Delay.Order.Clear
