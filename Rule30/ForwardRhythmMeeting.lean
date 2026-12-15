import Rule30.ForwardRhythmRun

/-!
The two equality tests can be compared at a single end visit.
At the instant the front settles, the two selected physical cells
already coincide. The raw-bit alternative completes exactly eighty
rear units later without asking whether the probes coincide.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data budget panel)
open CTS (Program Config halted next)
open ForwardSlice (device Device)
open ForwardEdge (Port ray)
open ForwardLocal (now rate)
open ForwardBounce (coast scale)

def site (z : Port) (u : Nat) : Int := (u:Int)+ray z

variable {p : Program} {O n : Nat} {s : State} {c : Config p}

theorem Live.meeting (h : Live O n s c) (g : halted c) :
    let d := (data p).length
    ∃ t e, Command d (device p) s t ∧ Read d t.front t.carry e ∧ e.bit=none ∧
      t.marker=s.marker ∧ site e.port (now d e.port.pose)=site t.marker.port (now d e.port.pose) ∧
      now d (e.out d)=now d e.port.pose+80*budget d (scale n c.tape) := by
  have a := h.front
  have b := h.edge.position
  rw [g] at a b
  obtain ⟨e,r,u,_,_,f⟩ := a.drain
  obtain ⟨v,i,j,o,l,z,_⟩ := f.stop
  let d := (data p).length
  refine ⟨⟨e.out d,e.clock,s.marker,(s.slot+1)%p.size⟩,v,
    ⟨e,false,r,u,?_,rfl,rfl⟩,i,j,rfl,?_,?_⟩
  · rw [h.slot,h.label,ForwardTandem.instruction]
    exact .done
  · dsimp only [site]
    rw [z.position,b,show ForwardBounce.level n []=3*n by simp [ForwardBounce.level,Queue.limit]]
  rw [g,empty_scale,Hit.out,now,now]
  dsimp only [coast]
  rw [o,l,eight,ForwardDuet.times,ForwardDuet.times,rate _ 8,rate _ 2,rate _ 8]
  omega

inductive Trail (d : Nat) (D : Device) : State → Nat → State → Prop
  | stay {s} : Trail d D s 0 s
  | run {s t u n} : Command d D s t → Trail d D t n u → Trail d D s (n+1) u

theorem Live.depth (h : Live O n s c) (g : ¬Halts next halted c) (m : Nat) :
    ∃ t : State, Trail (data p).length (device p) s m t ∧ Live O (n+m) t (iterateSource next c m) ∧
      ray t.marker.port<(panel p).tap (3*m) := by
  induction m generalizing s n c with
  | zero =>
    refine ⟨s,.stay,h,?_⟩
    rw [h.marker.1]
    exact (panel p).decreasing (by omega)
  | succ m ih =>
    obtain ⟨a,q,f⟩ := h.step (fun i => g ⟨0,i⟩)
    have e : ¬Halts next halted (next c) := by
      rintro ⟨k,u⟩
      exact g ⟨k+1,u⟩
    obtain ⟨t,v,i,_⟩ := ih f e
    rw [show n+(m+1)=n+1+m by omega]
    refine ⟨t,.run q v,i,?_⟩
    rw [i.marker.1]
    exact (panel p).decreasing (by omega)

end Rule30.ForwardRhythm
