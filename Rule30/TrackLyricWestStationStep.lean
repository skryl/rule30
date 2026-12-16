import Rule30.TrackLyricWestStationClock

/-! Each stationary reading selects the same branch as the physical
clearance at a genuine Queue launch. One pair advances one command,
including while the original tape length is still unknown. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

def step (p : CTS.Program) (k : Nat) (r : Pair) (c : Clock) : Option Clock :=
  let d := settle p k r c
  (read p k (base d) r).map fun a => update p k a d

variable {p : CTS.Program} {w u v z : Word} {k q s t : Nat} {c : Clock} {a : Bool}

theorem command (e : line p w k=a::v) :
    line p w (k+1)=v++Queue.production p (3*k) a := by
  change HiddenTile.Ivy.Fifo.line p w k=_ at e
  change HiddenTile.Ivy.Fifo.line p w (k+1)=_
  have d : Queue.phase p (3*k)=HiddenTile.Ivy.Fifo.cursor p k := by
    apply Fin.ext
    change 3*k/3%p.size=k%p.size
    rw [Nat.mul_div_cancel_left k (by decide : 0<3)]
  rw [HiddenTile.Ivy.Fifo.tick,e,Queue.production,d]
  cases a
  · simp [HiddenTile.Ivy.Fifo.takeOne]
  rfl

theorem loaded (g : scanAt p w k q s (a::u) z) :
    ready p w (k+1) (update p k a (.scan q s)) := by
  obtain ⟨r,l,rfl,d⟩ := g
  rw [List.cons_append] at r
  rw [List.length_cons] at l
  refine ⟨u,z++Queue.production p (3*k) a,?_,by omega,append ..,?_⟩
  · rw [command r,List.append_assoc]
  rw [Nat.add_right_comm,d,←launch,Queue.pop,←Nat.mul_succ,launch]

theorem active (o : opening p w k t) (g : liveAt p w k q) (e : line p w k=a::v) :
    ready p w (k+1) (update p k a (.live q)) := by
  obtain ⟨l,h⟩ := g
  have x : Empty.expanded p w k := by unfold Empty.expanded;rw [e,List.length_cons];omega
  have y : w≠[] := by
    intro b
    have f : line p w 0=[] := b
    have := Empty.beforeEnd (j:=k) (by rw [e];simp) f
    omega
  have u := West.Clock.advance o e
  have b : q=t/period p := Nat.add_right_cancel (h.trans (measured o).2.symm)
  refine ⟨by omega,?_⟩
  rw [b,Slots.duration o x y e]
  exact (measured u).2

theorem progress (o : opening p w k t) (g : settled p w k c) (e : line p w k=a::v) :
    ready p w (k+1) (update p k a c) := by
  cases c with
  | live q => exact active o g e
  | scan q s =>
    obtain ⟨b,u,z,d⟩ := g
    have h := d.1
    rw [e,List.cons_append] at h
    obtain rfl := (List.cons.inj h).1
    exact loaded d

theorem empty (g : ready p w k c) (e : line p w k=[]) :
    step p k (sample p w k) c=none := by
  simp only [step,chosen (resolve g),e]
  rfl

theorem next (o : opening p w k t) (g : ready p w k c) (e : line p w k=a::v) :
    ∃d u,step p k (sample p w k) c=some d ∧ ready p w (k+1) d ∧ opening p w (k+1) u := by
  simp only [step,chosen (resolve g),e,List.head?_cons,Option.map_some]
  exact ⟨_,_,rfl,progress o (resolve g) e,West.Clock.advance o e⟩

end Rule30.TrackLyric.West.Station
