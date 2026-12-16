import Rule30.DoubleRelayBobbinScriptDeckFit

/-! Simulation of each script machine instruction, including an empty read, a rewind, either zero-test branch and halt. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

variable {Q : Type} {bs : List Bool} {s : Config Q} {w : List (Cell Q)}

def advance (p : Program Q) (w : List (Cell Q)) :=
  let c := controller p
  if kind c w=.prefix then Track.step c (Track.step c w) else Track.step c w

theorem instruction (p : Program Q) (e : Holds bs s w) (g : ¬stopped p s) :
    Holds bs (step p bs s) (advance p w) ∧ Path (controller p) w (advance p w) := by
  obtain ⟨n,u,v,a,b,rfl⟩ := e
  have m := a.same b (select (p s.pc))
  have loc := ordinary p s.pc u v m
  have chk := split p s.pc u v m
  dsimp only at chk
  rw [advance,loadedKind]
  unfold stopped at g
  cases h : p s.pc with
  | halt => contradiction
  | inc d r =>
    have t := loc (by rw [h];rfl)
    rw [mode,if_neg (by decide),t.step]
    refine ⟨?_,.single t⟩
    rw [h,Script.step,h]
    exact ⟨_,_,_,a.inc d r,b.inc d r,by cases d <;> rfl⟩
  | rewind r =>
    have t := loc (by rw [h];rfl)
    rw [mode,if_neg (by decide),t.step]
    refine ⟨?_,.single t⟩
    rw [h,Script.step,h]
    exact ⟨_,_,_,a.rewind r,b.rewind r,rfl⟩
  | read y z =>
    have t := chk (by rw [h];rfl)
    rw [h,select,a.bit] at t
    rw [mode,if_pos rfl,t.step,(release ..).step]
    refine ⟨?_,.cons t (.single (release ..))⟩
    rw [h,Script.step,h,select]
    let r := if s.tape.headD false then y else z
    refine ⟨_,_,_,a.read r,b.read r,?_⟩
    simp [dest,r,repair]
    all_goals simp
  | dec d r z =>
    have t := chk (by rw [h];rfl)
    rw [h,select,a.test] at t
    rw [mode,if_pos rfl,t.step,(release ..).step]
    refine ⟨?_,.cons t (.single (release ..))⟩
    rw [h,Script.step,h,select,adjusted,adjusted]
    refine ⟨_,_,_,a.left d r z,b.right d r z,?_⟩
    have e := down_pc s d r z
    unfold down at e
    rw [e]
    rfl

theorem occupied (e : Holds bs s w) : w≠[] := by
  obtain ⟨_,_,_,_,_,rfl⟩ := e
  exact active _ _ _

theorem done (p : Program Q) (e : Holds bs s w) (z : stopped p s) :
    Move (controller p) w [] := by
  obtain ⟨_,u,v,a,b,rfl⟩ := e
  exact halt p s.pc u v (a.same b _) (by rw [show p s.pc=.halt from z];rfl)

end Rule30.DoubleRelay.Bobbin.Script.Deck
