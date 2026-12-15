import Rule30.ForwardLoomSpoolResult

/-! The same receiver and unchanged period expose the genuine
empty launch at different command counts. All successful inputs
of a given size start in distinct frames of one original row. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (live state)
open Rotor.Front.Pair.Compass.Queue (launch)
open Spark.Source (program)
open Ruler (frame)

variable {n b c z k : Nat} {s w v : Word}

theorem command (h : Valid n b z s) (l : c≤n) :
    horizon n (input n b c z s)=index n z := by
  rw [horizon,steps,h.density l,index]

theorem notYet (h : Valid n b z s) (l : Fold.legal n b c) (a : k<index n z) :
    let u := input n b c z s
    run (code.row u) (stamp n u k) (point n u k)=false := by
  have g : live program (input n b c z s) k := fun _ d => earlier h l _ (by omega)
  apply Bool.eq_false_iff.mpr
  exact fun e => earlier h l _ a (((h.past (h.bound l)).history g
    (by rw [command h (h.bound l)];omega)).mp e)

theorem linked (h : Valid n b z s) (l : c≤n) (a : b≤c) :
    let u := input n b c z s
    code.row u=frame (Fold.commonRow n) (start n u) := by
  dsimp only
  rw [(h.past l).installed,mounted,h.expand l]
  have g := Fold.phase n h.previous l
  rw [show b-c=0 by omega,Fold.shift,show Fold.diff 0=0 from rfl,Nat.mul_zero,Nat.add_zero] at g
  rw [Fold.baseRow,full,g];rfl

theorem launchDate (h : Valid n b z s) (l : c≤n) (a : b≤c) :
    let u := input n b c z s
    date n u=launch (address n u) u := by
  dsimp only
  rw [date,Fold.delay,←(h.past l).startAge,h.expand l,full,Fold.preserved n h.previous a]

theorem distinct (p : Past n w) (q : Past n v)
    (x : date n w=launch (address n w) w) (y : date n v=launch (address n v) v)
    (e : w≠v) : ticks n w≠ticks n v ∧ pin n w≠pin n v ∧ report n w≠report n v := by
  have g : start n w≠start n v := by
    intro r
    have u := Nat.eq_of_mul_eq_mul_left (Fold.positive n) r
    rw [x,y] at u
    have t := Rotor.Front.Pair.Compass.Queue.Fast.position (j:=address n w) (k:=address n v)
      (u:=w) (v:=v) (by rw [u])
    rw [t] at u
    exact e ((Rotor.Front.Pair.Compass.Queue.Fast.comparison ..).mp (by rw [u]))
  have := p.total;have := q.total;have := p.geometry;have := q.geometry
  omega

theorem terminalAge (h : Valid n b z s) (a : Fold.good n b c) :
    let u := input n b c z s
    elapsedAt n u (index n z)=age n u := by
  have l : c≤n := h.bound (Or.inl a)
  have p := h.past l
  have t := p.bound
  rw [command h l] at t
  have g := p.bridge (earlier h (Or.inl a))
  rw [t,h.expand l] at g
  have f := p.equalTime
  rw [h.expand l] at f
  rw [full,Fold.elapsedAt n h.previous a] at g
  exact Nat.add_left_cancel (g.trans f.symm)

theorem terminalStamp (h : Valid n b z s) (a : Fold.good n b c) :
    let u := input n b c z s
    stamp n u (index n z)=ticks n u :=
  congrArg (Fold.period n * ·) (terminalAge h a)

theorem terminalPoint (h : Valid n b z s) (a : Fold.good n b c) :
    let u := input n b c z s
    point n u (index n z)=pin n u := by
  have l : c≤n := h.bound (Or.inl a)
  have p := h.past l
  dsimp only
  rw [point,terminalStamp h a,←command h l,p.bound,p.position]

theorem genuine (h : Valid n b z s) (a : Fold.good n b c) :
    let u := input n b c z s
    let q := clock n u
    let i := index n z
    live program u i ∧ CTS.halted (state program u i) ∧
    q.parse (q.row (age n u)) (3*Fold.index n) []=true ∧
    stamp n u i=ticks n u ∧ point n u i=pin n u ∧ release n u (pin n u)=true := by
  have l : c≤n := h.bound (Or.inl a)
  have p := h.past l
  have t := p.bound
  rw [command h l] at t
  have f := first h a
  have g := p.launched (k:=index n z) f.2
  have r : (state program (input n b c z s) (index n z)).tape=[] := f.1
  dsimp only at g
  rw [t,r,terminalAge h a] at g
  exact ⟨f.2,f.1,g,terminalStamp h a,terminalPoint h a,(contact h l).mpr a.1⟩

end Rule30.ForwardLoom.Spool
