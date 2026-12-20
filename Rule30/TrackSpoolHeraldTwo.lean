import Rule30.TrackSpoolHeraldPair

/-!
The fixed universal program needs just two positive tests on the
pop stream and a clock modulo eight. The window, the state of
the monitor and the length of the queue can all be discarded.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
set_option Elab.async false
set_option maxHeartbeats 880000

variable {p : CTS.Program} {i : Nat} {x : CTS.Config p}

def Marks (x : CTS.Config p) (i : Nat) :=
  i%8=2 ∧ High x i ∧ High x (i+18)

theorem highPhase {w : Word} (e : p.size=8) (h : High (CTS.initial p w) i) :
    (iterateSource CTS.next (CTS.initial p w) i).phase.val=i%8 := by
  have a := Pop.phase (x:=w) (q:=p) (i:=i) (r:=(iterateSource CTS.next (CTS.initial p w) i).phase.val)
    ⟨h,rfl⟩
  exact a.symm.trans (congrArg (fun n => i%n) e)

theorem pair_iff {w : Word} (e : p.size=8) :
    Pair (CTS.initial p w) i ↔ Marks (CTS.initial p w) i := by
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    rw [highPhase e a] at b
    exact ⟨b,a,c⟩
  rintro ⟨a,b,c⟩
  exact ⟨⟨b,(highPhase e b).trans a⟩,c,(highPhase e c).trans (by omega)⟩

theorem inside (e : p.size=8) (h : Sees x) : Pair x 0 := by
  obtain ⟨a,v,b⟩ := h
  have d : 18<x.tape.length := by rw [b,List.length_append];change 18<19+v.length;omega
  have l := Timing.cut x 18 d
  have g : x.tape.head?=some true := by rw [b];rfl
  have j : (iterateSource CTS.next x 18).tape.head?=some true := by rw [l.2,b];rfl
  have k : (iterateSource CTS.next x 18).phase.val=4 := by
    rw [l.1]
    change (x.phase.val+18)%p.size=4
    rw [a,e]
  exact ⟨⟨g,a⟩,j,k⟩

theorem marks_of_window {w : Word} (e : p.size=8) (h : WindowAt (CTS.initial p w) i) :
    Marks (CTS.initial p w) i := by
  have r := inside e h
  apply (pair_iff e).mp
  unfold Pair Pop High at r
  simp only [Nat.zero_add,←Code.plus,Nat.add_zero] at r
  exact r

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

include ne in
theorem two_iff (safe : Weave.Counter.Safe c w) (f : Frames a c w u) :
    (∃i,Marks (cfg (a.program c) false u) i) ↔ Halts (Track.step c) (·=[]) w := by
  let q := Weave.program (Track.machine (a.program c)).compile
  have e : q.size=8 := rfl
  constructor
  · rintro ⟨i,h⟩
    have r := (pair_iff (i:=i) (w:=Weave.input u) e).mpr h
    exact Classical.byContradiction fun no =>
      Pair.exclude (starts a c) (never a c ne safe f no) i r
  intro h
  obtain ⟨i,z⟩ := (early_iff a c ne safe f).mpr h
  exact ⟨i,marks_of_window (i:=i) (w:=Weave.input u) e z⟩

namespace Fixed
variable {m : Nat} (program : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem two_reads :
    let x := seed (Universal.number program s)
    (∃i,i%8=2 ∧ High x i ∧ High x (i+18)) ↔ Halts (Two.step program) (Two.stopped program) s := by
  let t := Track.Fixed.start (Universal.number program s)
  let d := Weave.Counter.Small.machine Universal.program
  let b := Weave.Counter.Small.symbols Universal.size
  have f : Frames b d (Weave.Counter.Small.input t) (word (Universal.number program s)) :=
    load b d (Weave.Counter.Small.present t)
  obtain ⟨safe,g⟩ := Weave.Counter.Small.correct Universal.program t
  exact (two_iff b d (Weave.Counter.Small.nonempty _) safe f).trans
    (g.trans (Universal.fixed program s))

end Fixed
end Rule30.TrackSpool.Herald
