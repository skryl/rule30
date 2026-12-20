import Rule30.TrackSpoolQuotientDelayTraceRead

/-!
At three ticks past the pulse, the queue left after two further source
steps has a distributed representation on a single row. The appendants
are selected by two adjacent ordinary cells. A decoding function removes
spent leading zeros from the suffix and interprets these pending writes.
There is no physical concatenation or unbounded reread theorem here.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact.Trace
open Order (Word)
open HiddenTile HiddenFollow.Phase
open Arithmetic (Unitriangular Transform)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def rest (r : Word) (a b : Bool) :=
  r.drop (if a && b then 0 else if a || b then 1 else 2)
def applyWrites (p : CTS.Program) (q : Fin p.size) (r : Word) (e f : Bool) :
    CTS.Config p :=
  ⟨after p q, r ++ (if e then p.rules q else []) ++
    (if f then p.rules (Tag.next (p:=p) q) else [])⟩
def leftOver (p : CTS.Program) (i : Fin p.size) (n : Nat) (x : Row) :=
  rest (suffix p i n x) (observe x).a (observe x).b
def output (p : CTS.Program) (i : Fin p.size) (n : Nat) (x : Row) :=
  applyWrites p (Tag.rotate (p:=p) i (n+2)) (leftOver p i n x) (x (-10)) (x (-11))

variable {p : CTS.Program} {i : Fin p.size} {w : Word} (h : Fits p i w)
  (a b : Bool)
include h

theorem remainder :
    let c := Tag.state p i (a::b::w)
    c.tape.drop 2=rest (Tag.writes p (after p i) w) a b ∧
    c.phase=Tag.rotate (p:=p) i (w.length+2) := by
  have g := Tag.sweep (p:=p) i (a::b::w) []
  rw [List.append_nil,List.nil_append,Tag.writes,Tag.writes,h.one,h.two] at g
  dsimp only
  rw [Tag.state,g]
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem arbitrary (e f : Bool) :
    let c := Tag.state p i (a::b::w)
    let y := execute (sample p i a b w) e f
    leftOver p i w.length y=c.tape.drop 2 ∧
    applyWrites p (Tag.rotate (p:=p) i (w.length+2)) (leftOver p i w.length y)
      (observe y).e (observe y).f=applyWrites p c.phase (c.tape.drop 2) e f := by
  obtain ⟨u,_,v⟩ := stored i a b w e f
  obtain ⟨d,k⟩ := remainder h a b
  dsimp only
  rw [leftOver,u,v,d,k]
  exact ⟨rfl,rfl⟩

theorem two :
    let c := Tag.state p i (a::b::w)
    let t := time p i a b w
    let x := board p i a b w
    let y := frame x (t+3)
    c.tape=y (-10)::y (-11)::c.tape.drop 2 ∧
    leftOver p i w.length y=c.tape.drop 2 ∧
    output p i w.length y=CTS.next (CTS.next c) := by
  have g := head i a b w
  obtain ⟨s,t⟩ := adjacent g
  have u := (arbitrary h a b (a || b) (a && b)).1
  rw [unedited g] at u
  dsimp only
  rw [Ruler.add]
  change (Tag.state p i (a::b::w)).tape=frame (sample p i a b w) 3 (-10)::
    frame (sample p i a b w) 3 (-11)::_ ∧ _ ∧ _
  refine ⟨by rw [s,t];exact front_tape h a b,u,?_⟩
  change output p i w.length (frame (sample p i a b w) 3)=_
  rw [output,s,t,u,←(remainder h a b).2]
  have k := front_tape h a b
  generalize Tag.state p i (a::b::w)=c at k ⊢
  let r := c.tape.drop 2
  change c.tape=_::_::r at k
  change applyWrites p c.phase r _ _=_
  obtain ⟨j,v⟩ := c
  change v=_ at k
  cases a <;> cases b <;> simp [applyWrites,CTS.next,k,after,Tag.next]

end Rule30.TrackSpool.Quotient.Delay.Compact.Trace
