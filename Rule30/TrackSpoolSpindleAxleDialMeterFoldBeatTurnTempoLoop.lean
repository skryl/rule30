import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoWrite

/-!
A physical update, a parity-dependent direction write, and a
subsequent update controlled by that write recur on one row.
The observed state has period eight. At distance four the same low bit is
processed with the opposite direction.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

variable {z : Row} {k : Nat} {s : Pulse.State}

theorem four (s : Pulse.State) (k : Nat) :
    let a := exec s k
    exec s (k+4)={a with dir:=!a.dir,hi:=a.hi ^^ a.lo} := by
  have g : ∀p u d b : Bool,
      let a : Pulse.State := ⟨p,u,d,b⟩
      op (op (op (op a)))={a with dir:=!a.dir,hi:=a.hi ^^ a.lo} := by decide +kernel
  simp only [exec]
  exact g (exec s k).en (exec s k).lo (exec s k).dir (exec s k).hi

theorem eight (s : Pulse.State) (k : Nat) : exec s (k+8)=exec s k := by
  rw [show k+8=k+4+4 by omega,four,four]
  simp

theorem Running.cycle (h : Running z s) (k : Nat) :
    enabled z (k+4)=enabled z k ∧ dir z (k+4)=(!dir z k) ∧
    poll z (k+4) (site (k+4)+2)=poll z k (site k+2) ∧
    ∀i : Fin 5,poll z (k+8) (site (k+8)+↑i.val)=poll z k (site k+↑i.val) := by
  have g := (h (k+4)).state
  rw [four] at g
  have w := (Pulse.sites (h (k+4))).2.2.1
  rw [four] at w
  obtain ⟨a,b,_,_⟩ := g
  obtain ⟨d,e,_,_⟩ := (h k).state
  refine ⟨a.trans d.symm,b.trans (congrArg Bool.not e.symm),w.trans (Pulse.sites (h k)).2.2.1.symm,?_⟩
  have m := h (k+8)
  rw [eight] at m
  exact fun i=>(m i.val i.isLt).symm.trans (h k _ i.isLt)

theorem Running.step (h : Running z s) (k : Nat) :
    enabled z (k+1)=(!enabled z k) ∧
    value z (k+1)=out z k ∧
    out z k=(value z k+if enabled z k then (if dir z k then 1 else 3) else 0)%4 ∧
    dir z (k+1)=(dir z k ^^ (!enabled z k && decide (value z k%2=1))) ∧
    (enabled z k=false → dir z (k+1)=direction z k) := by
  obtain ⟨a,b,c,_,_,u⟩ := (h k).state
  have g : Read z (k+1) (op (exec s k)) := by rw [←exec];exact h _
  obtain ⟨d,e,f,_⟩ := g.state

  have q : ∀p b d a : Bool,let t : Pulse.State := ⟨p,b,d,a⟩
      (op t).dir=(t.dir ^^ (!t.en && decide (t.value%2=1))) := by decide +kernel
  rw [a,b,c,d,e,u]
  exact ⟨rfl,f,(Pulse.count _).1,
    q (exec s k).en (exec s k).lo (exec s k).dir (exec s k).hi,fun l=>((h k).hold l).symm⟩

theorem Running.branch (h : Running z s) (l : enabled z k=true) :
    enabled z (k+1)=false ∧ enabled z (k+2)=true ∧
    dir z (k+1)=dir z k ∧ direction z (k+1)=(dir z k ^^ decide (out z k%2=1)) ∧
    value z (k+2)=out z k ∧
    out z (k+2)=(out z k+if direction z (k+1) then 1 else 3)%4 := by
  obtain ⟨a,b,_,d,_⟩ := h.step k
  rw [l] at a d
  simp only [Bool.not_true,Bool.false_and,Bool.xor_false] at a d
  obtain ⟨e,f,_,g,r⟩ := h.step (k+1)
  rw [a] at e
  rw [a,d,b] at g
  simp only [Bool.not_false,Bool.true_and] at e g
  have v : value z (k+2)=out z k := by
    have w := (h (k+1)).state.1
    rw [a] at w
    rw [f,(h (k+1)).state.2.2.2.2.2,←b,(h (k+1)).state.2.2.1]
    simp [op,Pulse.State.write,Pulse.State.value,←w]
  refine ⟨a,e,d,(r a).symm.trans g,v,?_⟩
  rw [(h.step (k+2)).2.2.1,e,v,r a]
  simp only [if_true]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
