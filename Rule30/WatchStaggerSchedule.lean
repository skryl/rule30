import Rule30.WatchStaggerProgram

/-!
The left count can be chosen independently of the right count.
All mismatches produce a timed report. On equality the selected
digit determines how the ordinary program proceeds.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store

variable {x d r : Nat} {a b c u v : Bool}

private theorem expose (h : Word x a u v) (k : Nat) (cs : List Nat) :
    First (start 0 (k+1) x cs) (3*(!a).toNat) := by
  obtain ⟨bs,e⟩ : ∃ bs, program (k+1) cs=false::true::true::false::bs := by
    rw [program,commands,show 10*(k+1)=10*k+8+1+1 by omega,
      List.replicate_succ,List.replicate_succ]
    exact ⟨_,rfl⟩
  rw [start,e,pack]
  cases a
  · have j : allowed (op 2) x=true := by
      simp [op,allowed,List.replicate_succ,h.signals.1]
    have t := execute j (false::bs)
    apply t.report
    rw [alarm_iff,launchBits,Control.center,Control.edge]
    exact ⟨rfl,by rw [opcode]; exact (h.remainder.2.2 rfl).1⟩
  apply (Gap.refl _).report
  rw [alarm_iff,launchBits,Control.center,Control.edge]
  exact ⟨rfl,h.signals.1⟩

theorem early (h : Has x a b c) (lt : d<r) (cs : List Nat) :
    First (launchPair d r x cs) (stamp d+3*(!a).toNat) := by
  have t := checkpoint h d 0 (r-d-1+1) cs
  rw [Nat.zero_add,show d+(r-d-1+1)=r by omega] at t
  exact t.completes (expose (h.begin.2.advance d) _ _)

theorem late (h : Has x a b c) (lt : r<d) (cs : List Nat) :
    First (launchPair d r x cs) (stamp r+1) := by
  have t := checkpoint h r (d-r) 0 cs
  rw [Nat.add_zero,show d-r+r=d by omega] at t
  apply t.completes
  rw [start,show d-r=d-r-1+1 by omega,pack]
  let z := block (pack (d-r-1) (after (acquired x) r))
  let tail := plan route++plan cs
  have l : Gap (launchBits (program 0 cs) z) 1 (launchBits tail (tick true z)) :=
    Gap.single _ _ _ (by simp)
  apply l.report
  rw [alarm_iff,launchBits,Control.center,Control.edge]
  have m : Match z 1992 12 := Match.same (by unfold z block;omega)
  exact ⟨rfl,(m.tick true 0 (by decide))⟩

def full (d r x : Nat) (ops : List Instruction) :=
  launchPair d r x (train ops probe)

theorem schedule (h : Has x a b c) (d r : Nat) (ops : List Instruction) :
    let s := full d r x ops
    if d<r then First s (stamp d+3*(!a).toNat)
    else if r<d then First s (stamp r+1)
    else match verdict ops (answer a b c d) with
      | none => ¬alarm.eventually s
      | some i => First s (stamp d+88+(100*i+1)) := by
  dsimp only
  split
  · exact early h ‹_› _
  split
  · exact late h ‹_› _
  have e : d=r := by omega
  subst r
  obtain ⟨u,w⟩ := arrive h d (train ops probe)
  have p := exact_time ops u
  cases k : verdict ops (answer a b c d) <;> rw [k] at p
  · exact mt w.eventual.mp p
  rename_i i
  exact w.completes (n:=100*i+1) p

end Rule30.Watched.Control.Twelve.Stagger
