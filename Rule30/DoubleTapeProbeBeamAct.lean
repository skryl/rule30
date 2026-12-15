import Rule30.DoubleTapeProbeBeamReader

/-! Correctness of an instruction. The search and temporal
measurement occupy whole extra periods. Growth preserves the old
tap as a feasible starting point for the next westward search. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

variable {Q : Type} {s : Sensor Q} {t B : Nat} {c : Two.Config Q}

structure Ready (s : Sensor Q) (t : Nat) (c : Two.Config Q) (B : Nat) : Prop where
  valid : Within (full s t) c B
  phase : s.residue.val=t%16
  depth : s.west≤address (scale s)

theorem route.width (pc : Q) (u : Store) (q : Nat) (i : Two.Instr Q) :
    size u≤(route pc u q i).k+(route pc u q i).l := by
  cases i <;> simp only [route,size]
  all_goals first | omega | (split <;> dsimp only <;> omega)

theorem dispatch.bounds (a : Ready s t c B) (i : Two.Instr Q) :
    let r := dispatch s t i
    let d := distance s t i
    let v := scale s
    r.1.west=s.west+d ∧
    r.1.residue.val=(t+r.2)%16 ∧
    v≤scale r.1 ∧ scale r.1≤v+1 ∧
    r.2=Pass.delay (baseRow s t) i+pad v d := by
  let u := baseRow s t
  let q := Sweep.issue s.state.pc u i
  have g : size u≤q.k+q.l := route.width _ _ _ _
  have l : q.k+q.l≤size u+1 := (route.lower _ _ _ _).2
  have b : Origin u.mem := ⟨_,rfl⟩
  have eq : q.delay=Pass.delay u i := by unfold q;rw [issue.correct b]
  rw [dispatch.ready a.phase a.depth i]
  refine ⟨rfl,?_,g,l,congrArg (· + _) eq⟩
  change (s.residue.val+(q.delay+pad (scale s) (distance s t i)))%16=
    (t+(q.delay+pad (scale s) (distance s t i)))%16
  have := a.phase
  omega

theorem dispatch.row (a : Ready s t c B) (p : Q → Two.Instr Q) :
    let i := p s.state.pc
    let r := dispatch s t i
    let v := Pass.act p (full s t)
    full r.1 (t+r.2)=⟨v.pc,later v.data (pad (scale s) (distance s t i))⟩ ∧
      size v.data≤scale s+1 := by
  have b : Origin (baseRow s t).mem := ⟨_,rfl⟩
  have l : size (Pass.command (baseRow s t) (p s.state.pc))≤scale s+1 :=
    (Sweep.act.correct (u:=full s t) b p).2
  refine ⟨?_,l⟩
  dsimp only
  rw [dispatch.ready a.phase a.depth _,issue.correct b]
  simp only [close,full,Pass.act,later,put,Pass.passage b.valid b.pin]
  unfold baseRow start
  simp only [advance.add]

theorem Ready.step (a : Ready s t c B) (p : Q → Two.Instr Q) :
    let r := dispatch s t (p s.state.pc)
    Ready r.1 (t+r.2) (Two.step p c) (B+1) := by
  have e := dispatch.bounds a (p s.state.pc)
  have d := distance.correct a.depth t (p s.state.pc)
  refine ⟨?_,e.2.1,?_⟩
  · have v := a.valid
    have l := dispatch.row a p
    have b : Origin (full s t).data.mem := ⟨_,rfl⟩
    have h := Pass.transfer v.spec b.pin p
    rw [l.1]
    exact ⟨⟨h.1,later.holds h.2 l.2 _⟩,v.sized.step p,Pass.limit v (p s.state.pc)⟩
  rw [e.1,d]
  exact address.mono e.2.2.1

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
