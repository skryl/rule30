import Rule30.DoubleRelayBobbinTrackPostFlashRun

/-! A memoryless observer may start arbitrarily late. On a positive
input a later report arrives within half the elapsed post-break time
plus 79 ticks. No date enters the test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Echo (gap separate)
set_option Elab.async false

variable {x : Row} {n L b : Nat}

theorem recurring (h : Armed x (site n)) (cut : Nat) :
    (∃t,cut≤t ∧ alarm (run x t)=true) ↔ rings x := by
  constructor
  · rintro ⟨t,_,e⟩
    exact Classical.byContradiction (fun g => Bool.false_ne_true ((quiet h g t).symm.trans e))
  intro e
  obtain ⟨k,p⟩ := separate h e (-3) (show cut+11<cut+22 by omega)
  obtain ⟨t,l,_,z⟩ := nearby p
  exact ⟨t,l,z⟩

theorem revisit (h : Armed x (site n)) (e : first x (L+2)) (cut : Nat) (a : L≤cut) :
    ∃t,cut≤t ∧ alarm (run x t)=true ∧ 2*(t-cut)≤cut-L+157 := by
  let u := cut+22
  let m := (u-L+25)/26
  have v : u≤L+26*m := by unfold m; omega
  obtain ⟨k,_,g,p⟩ := gap h e (show cut+11<cut+22 by omega) (m:=m) (j:=L+26*m-u)
    (Nat.add_sub_of_le v) (i:=-3) (d:=13*m-4) (by unfold m u; omega)
  obtain ⟨t,l,b,z⟩ := nearby p
  exact ⟨t,l,z,by unfold m u at *; omega⟩

theorem bound (h : Armed x (site n)) (e : begins x b) (cut : Nat) :
    ∃t,cut≤t ∧ alarm (run x t)=true ∧
      (if cut≤b then t=b else 2*(t-cut)≤cut-b+158) := by
  by_cases a : cut≤b
  · exact ⟨b,a,e.1,by rw [if_pos a]⟩
  have f := (exact h).mp e
  have q := (Column.Heartbeat.first_miss h).mp f
  have g := f.1.1
  rw [show b+1=b-1+2 by omega] at q
  obtain ⟨t,l,p,r⟩ := revisit h q cut (by omega)
  exact ⟨t,l,p,by rw [if_neg a]; omega⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash
