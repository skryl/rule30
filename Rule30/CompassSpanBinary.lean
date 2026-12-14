import Rule30.CompassSpanProgram

/-!
For Queue, the two pop samples and the header determine the next
observation delay once the width has been measured.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span.Binary
open Pulse (Word)
open Plan (Target)
open CTS (next initial halted)
open Queue (Panel skip install panel data)

def letter (q : Panel) (x : Row) (j : Nat) : Option Bool :=
  if q.after x (2^j) (q.tap (j+1)) then
    if q.after x (skip j false) (q.tap (j+2)) then none else some false
  else some true

theorem head (q : Panel) (j : Nat) (w : Word) :
    letter q (q.deck j w) j=w.head? := by
  obtain ⟨t,h⟩ : ∃ t, q.Pop (q.deck j w) j w.head? t := by
    cases w with
    | nil => exact ⟨_,q.endMark j⟩
    | cons b u => exact ⟨_,q.symbol j b u⟩
  have g := ((Timed.Binary.popCheck q j w j _ t).mpr h)
  rw [Timed.Binary.pop,Bool.and_eq_true] at g
  have f := g.2
  rw [letter]
  split at f
  · rename_i z
    rw [if_pos z]
    exact (of_decide_eq_true f).2.symm
  rename_i z
  rw [if_neg z]
  exact (of_decide_eq_true f).2.symm

def inspect (size d mark B : Nat) (x : Row) : Report :=
  let q := Queue.board d x
  let W := width x B
  let j := position W q.P
  match letter q x j with
  | none => ⟨0,true,false⟩
  | some b =>
    let m := if b then Queue.read size d x j else 0
    ⟨q.P*skip j b+distance W m,false,decide (j/3%size=mark ∧ b=true)⟩

def program (p : Target) :=
  inspect p.prog.size (data p.prog).length p.mark.val

theorem align (p : CTS.Program) (j : Nat) (b : Bool) (w v : Word) :
    distance (2*((panel p).P*Queue.launch j (b::w))) (Queue.signals v)=
      (panel p).P*(2^(Queue.limit (j+3) w)*Queue.body v) := by
  rw [distance,tailBinary,Queue.signals,Queue.twice,Nat.mul_assoc]

theorem report (p : Target) {j B : Nat} {b : Bool} {w : Word}
    (g : covers (install p.prog j (b::w)) B) :
    program p B (install p.prog j (b::w))=
    ⟨(panel p.prog).P*Queue.cost p.prog j b w,false,
       decide (j/3%p.prog.size=p.mark.val ∧ b=true)⟩ := by
  unfold program inspect
  dsimp only
  rw [(Queue.hardware ..).1,lowBinary g,show letter (panel p.prog)
      (install p.prog j (b::w)) j=some b from head ..]
  dsimp only
  rw [Queue.signal,binaryWidth g,align,←Nat.mul_add]
  rfl

theorem correct (p : Target) :
    Correct p Queue.State (program p) := by
  intro c x B h g
  obtain ⟨j,a,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at a g ⊢
    subst i
    cases w with
    | nil =>
      unfold program inspect
      dsimp only
      rw [(Queue.hardware ..).1,lowBinary g,show letter (panel p.prog)
          (install p.prog j []) j=none from head ..]
      have z : Ruler.frame (install p.prog j []) 0=install p.prog j [] := by
        funext i; simp [Ruler.frame,run]
      simp [halted,Target.marked,next,z]
      exact ⟨j,rfl,rfl⟩
    | cons b w =>
      rw [report p g]
      have s : Queue.State (p:=p.prog) ⟨Queue.phase p.prog j,b::w⟩
          (install p.prog j (b::w)) := ⟨j,rfl,rfl⟩
      have u := Queue.guarded s ((Queue.step p.prog j b w false _).mpr ⟨rfl,rfl⟩)
      rw [Queue.ticks,(Queue.hardware ..).1] at u
      refine ⟨by simp [halted],?_,fun _ => Nat.mul_pos (Queue.fixedClock s).2 u.1,u.2⟩
      simp [Target.marked,Fin.ext_iff,Queue.phase]

theorem detects (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ n, (output (program p) (2*Queue.stamp p.prog w) ((Queue.code p.prog).row w) n).alarm=true :=
  marked (correct p) (Queue.ready ..) (queueStart p.prog w)

theorem stops (p : Target) (w : Word) :
    Halts next halted (initial p.prog w) ↔
      ∃ n, (output (program p) (2*Queue.stamp p.prog w) ((Queue.code p.prog).row w) n).empty=true :=
  empty (correct p) (Queue.ready ..) (queueStart p.prog w)

end Rule30.Rotor.Front.Pair.Compass.Span.Binary
