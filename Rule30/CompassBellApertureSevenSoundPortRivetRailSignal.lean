import Rule30.CompassBellApertureSevenSoundPortRivetRailLogic
import Rule30.CompassBellApertureSevenSoundPortRivetRailPass

/-! The last incoming cell of each transfer can be changed
at its actual time. This reverses the newly computed value and
continues through exactly the same remaining instructions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail

theorem transferred (p : Op) (qs : Program) (m : Int) (y x : Row) :
    let z:=run (board (p::qs) m y x) 7
    let u:=run (Sentry.flip z (m-5)) (1+ticks qs)
    Below u y (station m (p::qs)) ∧
    u (station m (p::qs))=evaluate qs (!act p (x m)) := by
  have l : Below (board (p::qs) m y x) (link m p (panel qs (m-6) y)) m :=
    fun _ h=>if_pos h
  obtain ⟨a,b⟩ := ((ready ..).below l).cross
  have e := (western l).1
  have q := remaining (qs:=qs) (x:=run (Sentry.flip (run (board (p::qs) m y x) 7) (m-5)) 1)
    (m:=m-6) (y:=y) (fun i g=>(a i g).trans (e i g))
  have f : board (p::qs) m y x m=x m := if_neg (by omega)
  rw [b,f,←run_add] at q
  rw [rest];exact q

theorem incoming (n : Nat) (ps qs : Program) (p : Op) (x : Row) :
    let L:=(ps++p::qs).length
    let m:=location L n ps.length
    let r:=evaluate ps (x (origin L n))
    let y:=install n (ps++p::qs) x
    run y (ticks ps+7) (m-5)=(!act p r) ∧
    Pin.Verdict (Pin.change y (m-5) (ticks ps+7)) (ticks (ps++p::qs)) n
      (evaluate qs (!act p r)) := by
  let L:=(ps++p::qs).length
  let m:=station (origin L n) ps
  have g := (loaded n (ps++p::qs) x).1
  have f : ticks (ps++p::qs)=ticks ps+7+(1+ticks qs) := by
    unfold ticks;rw [List.length_append,List.length_cons];omega
  rw [f] at g
  have e := endpointAfter ps (p::qs) n
  rw [←duration,f] at e
  have a := transferred p qs m (finish L n) (upper ps (origin L n) x)
  have b := advance ps (p::qs) (origin L n) (finish L n) x
  have h : finish L n=Pin.panel (Pin.base (ticks ps+7+(1+ticks qs)) n) := by rw [←f];rfl
  obtain ⟨v,c⟩ := readout ps qs p (origin L n) (finish L n) x
  have w := v.last.2.2
  rw [c,←run_add] at w
  refine ⟨w,?_⟩
  have u : station m (p::qs)=Pin.site (ticks ps+7+(1+ticks qs)) n := e
  dsimp only at a
  rw [←b,←run_add,u,storage] at a
  have a' := a.1
  conv at a' => arg 2;rw [h]
  have k := edited (m:=m-5) (x:=board (ps++p::qs) (origin L n) (finish L n) x)
    (k:=ticks ps+7) (t:=1+ticks qs) (n:=n) g a'
  rw [a.2] at k
  rw [f];exact k

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
