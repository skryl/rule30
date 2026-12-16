import Rule30.MovingReelGaugeCounter

/-!
The terminal check itself is an intervention point. Changing only
site 9 when the unmarked probe arrives suppresses the report forever.
The ordinary, unedited orbit supplies the reported singleton command.
-/
namespace Rule30.MovingReel.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (Alphabet Controller kind boundary machine)
open Center.Reverse (word)

theorem edited : allowed (Spark.altered pulse) 0 := by unfold allowed;decide +kernel

theorem veto {u : Word} (h : detector.eventually (seed u)) :
    let z := run (seed u) (143*u.length+132)
    first z 31 ∧ z 9=false ∧ ∀k,¬lit (run (Spark.altered z) k) := by
  have p := (report u).correct.mp h
  have a : At (seed (u++[])) false (u++[]) := rfl
  have q := a.visit
  rw [List.append_nil,show (false || u.contains true)=false by simp [p]] at q
  dsimp only
  rw [run_add,show run (seed u) (143*u.length)=check from q,deliver]
  refine ⟨hot,by decide +kernel,silent ?_ edited⟩
  intro j w
  rw [Spark.altered,Rotor.Front.Pair.Compass.Growth.replace,if_neg (by omega)]

variable {α : Type} {a : Alphabet α} {c : Controller α} {w : List α}
variable {u v : Word} {h : Nat}

theorem Activated.single (e : Activated a c w u h v)
    (d : detector.eventually (startPass v)) :
    let P := a.program c
    let k := DoubleRelay.Bobbin.Track.Timing.commands P u h
    let n := (reads v).length
    0<n ∧ first (startPass v) (143*n+163) ∧
    iterateSource CTS.next (boundary P u) (k+(40*n-30))=DoubleRelay.Bobbin.Track.Timing.warning P ∧
    DoubleRelay.Bobbin.Track.Ends (boundary P u) (k+40*n) := by
  have l : (reads v)[Coupler.Beacon.slot a]?=some (Coupler.Beacon.bit c w) := by
    rw [reads,DoubleRelay.Bobbin.Track.thin_tail];exact e.pass.reads
  have g : 0<(reads v).length := by
    apply Classical.byContradiction
    intro bad
    rw [List.getElem?_eq_none (by omega)] at l;contradiction
  have f := (report (reads v)).correct.mp d
  have blank : ∀x : Word,true∉x → x=List.replicate x.length false := by
    intro x
    induction x with
    | nil => intro _;rfl
    | cons b x ih =>
      intro l
      cases b
      · rw [List.length_cons,List.replicate_succ]
        exact congrArg (List.cons false) (ih (by simpa using l))
      simp at l
  let P := a.program c
  have out : DoubleRelay.Bobbin.Track.Select P u h=List.replicate (reads v).length false := by
    have q := e.pass.finish
    rw [DoubleRelay.Bobbin.Weave.Machine.state,e.pass.register,DoubleRelay.Bobbin.Track.substitute] at q
    have m := (Prod.mk.inj q).2.symm
    change DoubleRelay.Bobbin.Track.Select P u h=(reads v).flatMap (DoubleRelay.Bobbin.Track.emit P) at m
    rw [m];conv => lhs;rw [blank _ f,DoubleRelay.Bobbin.Track.emit_zeros]
  have a1 := DoubleRelay.Bobbin.Track.Timing.reached P u h (a.program_pos c) e.pass.height
  rw [out] at a1
  dsimp only
  refine ⟨g,e.alarm.1 (e.alarm.correct.mp d),?_,?_⟩
  · rw [Code.plus,boundary,a1]
    exact DoubleRelay.Bobbin.Track.Timing.last30 P (a.program_pos c) _ g
  have r : DoubleRelay.Bobbin.Track.Ends (boundary P (List.replicate (reads v).length false))
      (40*(reads v).length) := by
    intro j
    rw [show 40*(reads v).length=20*DoubleRelay.Bobbin.Track.Timing.mass false (reads v).length by
      simp [DoubleRelay.Bobbin.Track.Timing.mass];omega]
    exact DoubleRelay.Bobbin.Track.Timing.zero_first P (a.program_pos c) false _ j
  exact r.earlier a1 (by omega)

end Rule30.MovingReel.Gauge
