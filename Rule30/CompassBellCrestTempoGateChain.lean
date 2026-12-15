import Rule30.CompassBellCrestTempoGateDock

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
open Restart (Past Bits)
open Port (port contact center extent)

def margin (k : Nat) := 10*k+91
def duration (k : Nat) := 9*k
def origin (n k : Nat) := port n+7*↑k

def chain (n : Nat) : Bits → Row
  | [] => socket n
  | b::bs => paint (origin n (b::bs).length) b (chain n bs)

def State (x : Row) (n : Nat) (s : Bool) (bs : Bits) :=
  Strip x (origin n bs.length) 10 (word s) ∧ ∀i<origin n bs.length,x i=chain n bs i

def execute (s : Bool) : Bits → Bool
  | [] => s
  | b::bs => execute (nand s b) bs

variable {x : Row} {n : Nat} {s b c : Bool} {bs : Bits}

theorem State.ready (p : State x n s (b::bs)) :
    Prepared x (origin n (b::bs).length) s b (chain n bs) := p

theorem State.next (p : State x n s (b::bs)) :
    State (run x 9) n (nand s b) bs := by
  have h := p.ready.next
  rw [show origin n (b::bs).length-7=origin n bs.length by
    unfold origin;rw [List.length_cons];omega] at h
  exact h

theorem State.command (p : State x n s (b::bs)) :
    State (Five.Stock.flip x (origin n (b::bs).length-1)) n s ((!b)::bs) := p.ready.command

theorem State.control (p : State x n s (b::bs)) :
    State (Five.Stock.flip x (origin n (b::bs).length+8)) n (!s) (b::bs) := p.ready.control

theorem across (as : Bits) (p : State x n s (as++bs)) :
    State (run x (duration as.length)) n (execute s as) bs := by
  induction as generalizing x s with
  | nil => exact p
  | cons b as ih =>
    rw [List.cons_append] at p
    rw [execute,show duration (b::as).length=9+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

theorem State.finish (p : State x n s bs) :
    Port.Final (run x (duration bs.length+10+69)) false true n (execute s bs) := by
  have f := across (bs:=[]) bs (by rw [List.append_nil];exact p : State x n s (bs++[]))
  rw [State,show origin n ([] : Bits).length=port n by simp [origin],chain] at f
  rw [Nat.add_assoc,run_add]
  exact socketStep f.1 f.2

theorem State.correct (p : State x n s bs) (m : margin bs.length≤n) :
    Outcome x 0 (execute s bs) (contact n (duration bs.length+10)+20) := by
  have g := p.finish.alarm (by unfold margin at m;unfold duration;omega)
  rw [(Five.fixed _).1] at g
  cases e : execute s bs with
  | false =>
    rw [e,Outcome] at g
    rw [Outcome]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] at g ⊢
    have f : ∀i,¬detector.fires (run x i) := by
      intro i
      by_cases u : i<contact n (duration bs.length+10)+due false true false false
      · exact g.1 _ (by omega) u
      exact g.2 _ (by omega)
    exact ⟨fun i _ _ => f i,fun i _ => f i⟩
  | true => rw [e] at g;exact g

theorem State.asks (p : State x n s (b::bs)) :
    Stock.asked x (origin n (b::bs).length) ↔ s=true := by
  rw [Stock.asked,p.ready.uses,signal p.1]

theorem State.tests (p : State x n s (b::c::bs)) :
    let j := origin n (b::c::bs).length
    Stock.asked (run x 9) (j-7) ↔ ¬(Stock.asked x j ∧ x (j-1)=true) := by
  dsimp only
  rw [show origin n (b::c::bs).length-7=origin n (c::bs).length by
    unfold origin;rw [List.length_cons];omega,p.asks,p.next.asks,p.ready.literal]
  cases s <;> cases b <;> decide

theorem State.diagnostic (p : State x n s (b::bs)) (m : margin (b::bs).length≤n) :
    let j := origin n (b::bs).length
    (detector.eventually (Five.Stock.flip x (j-1)) ↔ execute (nand s (!b)) bs=true) ∧
    (detector.eventually (Five.Stock.flip x (j+8)) ↔ execute (nand (!s) b) bs=true) :=
  ⟨outcome (p.command.correct m),outcome (p.control.correct m)⟩

theorem west (n : Nat) (bs : Bits) :
    Past (chain n bs) (Restart.base (extent n (duration bs.length+10))) := by
  induction bs with
  | nil => exact lower n
  | cons b bs ih =>
    let j := origin n (b::bs).length
    have l : Restart.base (extent n (duration bs.length+10))≤j-7 := by
      unfold Restart.base j origin port center
      rw [List.length_cons];omega
    have z := ih.underneath l tone 9
    rw [show Restart.base (extent n (duration (b::bs).length+10))=
      Restart.base (extent n (duration bs.length+10))-4*↑(9:Nat) by
      unfold Restart.base extent contact duration;rw [List.length_cons];omega]
    intro i hi
    rw [chain,paint,if_pos (by change i<j-16;omega)]
    exact z _ hi

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
