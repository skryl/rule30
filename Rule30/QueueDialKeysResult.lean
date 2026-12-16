import Rule30.QueueDialKeysFlight

/-! Stage-by-stage causal power. A change at the raw fresh input,
accumulated result, first write, or second write toggles the
all-time stationary verdict. All these tests use the same initial
row and the same two-cell observer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
open Compass.Pulse (Word)
open QueueVeto
open CyclicScan
open Ruler (frame)

variable (q : Fold.Request)

def controls (s : Nat) (i : Int) (z : Bool) :=
  clean q (Fold.buildAt q+s) (home q+i)=z ∧
  trial q s i (Fold.buildAt q+s) (home q+i)= !z ∧
  trial q s i (Fold.contact Frontier.fixed q) (Fold.port q)= !Fold.result q ∧
  verdict q (trial q s i) (!Fold.result q)

def reads (u : Word) (p : Bool) :=
  let j := place q.w u
  let s := stage u
  let c := Duet.fold u (!q.b)
  controls q s j c ∧ controls q s (j-9) p ∧
  controls q (s+2) (j-7) p ∧ controls q (s+9) (j-7) (c ^^ p)

theorem switch {s : Nat} {i : Int} {z : Bool} (h : mounted q)
    (e : effective q.w q.b s i) (l : run (Frontier.train q.w q.b) s i=z) :
    controls q s i z := by
  have r : s≤wait q := e.1
  have t := e.2.1
  have := longer q
  have a := (raw h s i (by omega)).trans l
  have g := output h e
  refine ⟨a,?_,Output.arrives h g,Output.report h g⟩
  rw [trial,if_neg (by omega),Nat.sub_self,run,Copper.flip,if_pos rfl,a]

theorem each (u : Word) (p : Bool) (v : Word) (h : mounted q) (a : q.w=u++p::v) :
    reads q u p := by
  have g := Frontier.input q.w q.b
  rw [Frontier.layout] at g
  have z := Duet.Entry.inspect (u:=u) (p:=p) (v:=v) (by rw [←a];exact g)
    (by rw [←a];exact Duet.low _ _ _)
  exact ⟨switch q h (accumulator q.w q.b u (p::v) a) z.2.1,
    switch q h (operand q.w q.b u v p a) z.1,
    switch q h (stored q.w q.b u v p a) z.2.2.2.1,
    switch q h (answer q.w q.b u v p a) z.2.2.2.2⟩

variable (d : Nat) (b : Bool)

theorem initial (w : Word) :
    let q := Fold.request d w b
    controls q 0 (Frontier.edge q.w.length) (!b) := by
  let q := Fold.request d w b
  have a := Frontier.input q.w q.b
  have z := accumulator q.w q.b [] q.w (by simp)
  simp [stage,place] at z
  exact switch q (Fold.schedule d w b).2.1 z a.2.2

theorem original (u : Word) (p : Bool) (v : Word) :
    let w := u++p::v
    let q := Fold.request d w b
    Fold.strobe q (Fold.stage d w.length)<Fold.buildAt q ∧
    reads q u p ∧
    (Watched.alarm.eventually (Fold.start Frontier.fixed q) ↔
      Halts CTS.next CTS.halted (Fold.initial q)) := by
  let w := u++p::v
  let r := Fold.schedule d w b
  refine ⟨r.1,each _ _ _ (v++Parity.copies (Fold.budget d w.length-w.length)) r.2.1 ?_,
    (Fold.correct _ _).symm⟩
  simp [Fold.request,Fold.label,List.append_assoc,w]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
