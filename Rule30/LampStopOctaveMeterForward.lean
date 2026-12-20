import Rule30.LampStopOctaveMeterParityLive

/-!
A pending receiver survives one ordinary unary operation, even when
the input digit was changed at its first contact. The next slot can
start immediately with a bare timing read.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter
open Wander (Cmd space shift time value)
open Watch (Pending)
open Lookup (Flight)

variable {x : Row} {i : Int} {T : Nat} {u v : List Cmd} {a : Unary.Op} {d b : Bool}

theorem progress (h : Pending x i T (.op a::v) d) (m : 1776<i) (l : 3742≤T) :
    Pending (run x 3742) (i-1241) (T-3742) v (a.apply d) := by
  have f := h.fits
  rw [space,show (Cmd.op a).space=4983 by rfl] at f
  refine ⟨?_,by omega,?_,by omega⟩
  · have y := h.live.next.physical
    rw [show (Cmd.op a).ticks d=3742 by rfl,show (Cmd.op a).space=4983 by rfl,
      show i-519-↑(4983:Nat)+↑(3742:Nat)=i-1241-519 by omega] at y
    exact y
  obtain ⟨g,e⟩ := h.live.1.exit
  have c : Bridge.Arrival x (i-519) 531 (Tap.out d) (Tap.delay d) :=
    ⟨e,g,by cases d <;> decide⟩
  have w := h.live.2
  rw [Wander.remain,←Wander.rotate] at w
  obtain ⟨s,r,t,u1⟩ := Wander.advance (.op a) d
  obtain ⟨p,q⟩ := w.travel c r
  have z := (Watch.clock p q).2
  rw [t,u1,show (Cmd.op a).ticks d=3742 by rfl] at z
  have k : (531+shift (.op a::v)+3742)%34=(531+shift v)%34 := by
    rw [shift,show (Cmd.op a).phase=32 by rfl]
    omega
  apply Dock.restore (p:=531+shift (.op a::v))
  · intro j o
    rw [h.west _ (by omega),show T=3742+(T-3742) by omega,
      Watch.split_cover _ _ _ _ k,Nat.add_sub_cancel_left]
  intro j o
  rw [show (Cmd.op a).space=4983 by rfl] at s
  rw [show (-519:Int)-↑(T-3742:Nat)-↑(3742:Nat)=
    i-519-↑(Tally.width (Cmd.op a).extra)-↑(space v)-1194 by omega]
  exact (z j (by omega)).rephase (by rw [shift,show (Cmd.op a).phase=32 by rfl,
    show Tally.shift (Cmd.op a).extra=19 by rfl];omega)

theorem forward (f : Flight d (.op a::v) i b) :
    Flight (a.apply d) v (i-1241) b := by
  obtain ⟨p,q⟩ := f
  rw [space,time,show (Cmd.op a).ticks d=3742 by rfl,show (Cmd.op a).space=4983 by rfl,
    show (Cmd.op a).apply d=a.apply d by rfl] at p
  exact ⟨by omega,q⟩

theorem passed (h : Pending x i T ((.op a::.bare::u)++v) d)
    (m : 1776<i) (l : 3742≤T) (f : Flight d (.op a::.bare::u) i false) :
    detector.eventually x := by
  have r := progress h m l
  have g := Watch.Pending.arrive (v:=v) r (forward f)
  refine ⟨3742+time (a.apply d) (.bare::u),?_⟩
  rw [run_add]
  exact (found g.1 g.2).1

theorem missed (h : Pending x i T (.op a::.bare::v) d) (m : 1776<i) (l : 3742≤T)
    (y : value d (.op a::.bare::v)=true)
    (s : T=time d (.op a::.bare::v) ∨ T+3060≤time d (.op a::.bare::v))
    (e : ∀t,t<3742 → ¬detector.fires (run x t)) : ¬detector.eventually x := by
  rintro ⟨t,w⟩
  by_cases g : t<3742
  · exact e _ g w
  have r := progress h m l
  rw [time,show (Cmd.op a).ticks d=3742 by rfl,
    show (Cmd.op a).apply d=a.apply d by rfl] at s
  rw [show t=3742+(t-3742) by omega,run_add] at w
  exact miss r y (by omega) _ w

end Rule30.LampStop.Octave.Meter
