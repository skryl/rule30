import Rule30.HiddenTileRailCode

/-! The carry of a command sequence can leave the program
and enter the permanent period-26 memory. Early means one
on the permanent rail. -/
namespace Rule30.HiddenTile.Rail
open Buffer (Command Signal paint applyAll duration)
open Ruler (frame)

variable {x : Row} {j : Int} {b : Bool} {a : Command} {rs : List Command}

theorem capture (f : Field x j 0) (s : Signal x j b) : State (run x 68) (j-10) (!b) := by
  cases b
  · have q := s.2
    rw [show Buffer.wait false=0 by decide,Ruler.origin] at q
    exact high ⟨f,q⟩
  have g := f.hold (t:=17) (fun t l => s.1 t l)
  have u : State (frame x 17) j true := ⟨g,s.2⟩
  have v := start u
  have h := u.1.cut.hold (t:=51) (fun _ l => regular v (by decide) (by omega))
  have q := history v (t:=51) (by decide)
  rw [←Ruler.add] at h q
  exact atEnd h q

def port (rs : List Command) : Int := 141*↑rs.length

def chain : List Command → Row
  | [] => lane false 0
  | a::rs => paint (port (a::rs)) a (chain rs)

def Loaded (x : Row) (b : Bool) (rs : List Command) :=
  Signal x (port rs) b ∧ ∀ i<port rs, x i=chain rs i

theorem Loaded.ready (p : Loaded x b (a::rs)) : Buffer.Ready x (port (a::rs)) b a (chain rs) := p

theorem Loaded.next (p : Loaded x b (a::rs)) : Loaded (run x 830) (a.next b) rs := by
  have h := p.ready.advance
  rw [show port (a::rs)-141=port rs by unfold port;rw [List.length_cons];omega] at h
  exact h

theorem across (as : List Command) (p : Loaded x b (as++rs)) :
    Loaded (run x (duration as.length)) (applyAll b as) rs := by
  induction as generalizing x b with
  | nil => exact p
  | cons c as ih =>
    rw [List.cons_append] at p
    rw [applyAll,show duration (c::as).length=830+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

theorem Loaded.endState (p : Loaded x b rs) :
    Loaded (run x (duration rs.length)) (applyAll b rs) [] := by
  exact across rs (rs:=[]) (by rwa [List.append_nil])

theorem Loaded.free (p : Loaded x b []) : Field x 0 0 := by
  intro i l
  rw [Int.sub_zero]
  exact p.2 i l

theorem Loaded.capture (p : Loaded x b rs) :
    State (run x (duration rs.length+68)) (-10) (!(applyAll b rs)) := by
  rw [run_add]
  exact Rail.capture p.endState.free p.endState.1

theorem Loaded.latch (p : Loaded x b rs) (m : Nat) :
    run x (duration rs.length+68+68*m) (1-10*↑m)=(!(applyAll b rs)) := by
  rw [run_add]
  exact p.capture.read m

theorem Loaded.cleared (p : Loaded x b (a::rs)) (l : a.clear=false) :
    Loaded (run (Buffer.clearAt x (port (a::rs))) 48) false rs := by
  have h := p.ready.advanceClear l
  rw [show port (a::rs)-141=port rs by unfold port;rw [List.length_cons];omega] at h
  exact h

theorem Loaded.causal (p : Loaded x b (a::rs)) (l : a.clear=false) (m : Nat) :
    run (Buffer.clearAt x (port (a::rs))) (48+(duration rs.length+68+68*m))
      (1-10*↑m)=(!(applyAll false rs)) := by
  rw [run_add]
  exact (p.cleared l).latch m

end Rule30.HiddenTile.Rail
