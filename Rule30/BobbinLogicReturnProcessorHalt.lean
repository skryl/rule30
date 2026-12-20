import Rule30.BobbinLogicReturnProcessorTime

/-! Termination and ordinary command-time prediction. A true circuit
drains. A false circuit enters a permanent five-command loop. The
same fixed observation time works for either result. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def program (out : Bool → Tape) (last : Inst) (cs : List Inst) :=
  Energy.literal 1 (build out 0 last cs)

theorem dispatch (out : Bool → Tape) (last : Inst) (cs : List Inst) :
    Fifo.read (program out last cs) (stamp (program out last cs) (10*cs.length)) =
      ⟨1,out (eval [] last cs)⟩ := by
  have s : Emits (blank cs.length) (build out 0 last cs) (spent cs.length)
      (out (eval [] last cs)) := execute out 0 [] last cs rfl
  have c := Scale.closes (a:=build out 0 last cs) (p:=1) (q:=1) (i:=marks (blank cs.length))
    (by rw [s.route.1,closes])
  rw [s.route.2,marks_length,blank,List.length_replicate] at c
  rw [Fifo.exact,program,Energy.install,c]

theorem resume (f : Bool → State) (last : Inst) (cs : List Inst) :
    let w := program (fun b => Exact.key 1 (f b)) last cs
    Fifo.read w (stamp w (10*cs.length+1)) = f (eval [] last cs) := by
  dsimp only
  rw [stamp,generation,dispatch]
  exact Exact.unlock _ _

def stop (b : Bool) : Tape := if b then [] else [2]
def terminal (last : Inst) (cs : List Inst) := program stop last cs

theorem exhausts (last : Inst) (cs : List Inst) :
    (∃ t, line source (terminal last cs) t=[]) ↔ eval [] last cs=true := by
  rw [terminal,Fifo.halt,Depth.drop _ (10*cs.length),←Fifo.exact,dispatch]
  cases eval [] last cs
  · have h (k : Nat) : turns ⟨1,stop false⟩ k=⟨1,[2]⟩ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [turns,ih];rfl
    constructor
    · rintro ⟨k,l⟩
      rw [h] at l
      contradiction
    intro e
    contradiction
  exact iff_of_true ⟨0,rfl⟩ rfl

def snapshot (b : Bool) : Word := if b then [] else X

theorem landed (last : Inst) (cs : List Inst) :
    let w := terminal last cs
    let t := stamp w (10*cs.length+1)
    phase t=1 ∧ line source w t=snapshot (eval [] last cs) := by
  dsimp only [terminal]
  rw [stamp,produced,dispatch,←scan.write,←Fifo.read,dispatch]
  cases eval [] last cs <;> exact ⟨rfl,rfl⟩

theorem persistent {w : Word} {t : Nat} {b : Bool} (p : phase t=1)
    (q : line source w t=snapshot b) (k : Nat) :
    line source w (t+5*k)=snapshot b := by
  cases b
  · change line source w t=X at q
    change line source w (t+5*k)=X
    induction k with
    | zero => rw [Nat.mul_zero,Nat.add_zero,q]
    | succ k ih =>
      have e := produced w (t+5*k)
      rw [Fifo.read,ih,show phase (t+5*k)=1 from
        (show phase (t+5*k)=phase t by apply Fin.ext; simp [phase]).trans p] at e
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact e
  exact Bobbin.blank w t (5*k) q

def budget (last : Inst) (cs : List Inst) :=
  (10*cs.length+1)*(512*(terminal last cs).length)

theorem bounded (last : Inst) (cs : List Inst) :
    stamp (terminal last cs) (10*cs.length+1)≤budget last cs := by
  have s : Emits (blank cs.length) (build stop 0 last cs) (spent cs.length)
      (stop (eval [] last cs)) := execute stop 0 [] last cs rfl
  exact s.commands (by omega)

/-- No sweep detector is required. Choose a time from the circuit and
input size alone, and look at the raw queue after that many commands. -/
theorem timed (last : Inst) (cs : List Inst) (t : Nat)
    (h : budget last cs ≤ t) (p : t%5=1) :
    line source (terminal last cs) t = snapshot (eval [] last cs) := by
  have g := landed last cs
  have l := Nat.le_trans (bounded last cs) h
  have q := congrArg Fin.val g.1
  change stamp (terminal last cs) (10*cs.length+1)%5=1 at q
  obtain ⟨k,f⟩ : ∃k,t=stamp (terminal last cs) (10*cs.length+1)+5*k := by
    refine ⟨(t-stamp (terminal last cs) (10*cs.length+1))/5,?_⟩
    omega
  rw [f]
  exact persistent g.1 g.2 k

theorem command (last : Inst) (cs : List Inst) :
    line source (terminal last cs) (5*budget last cs+1)=[] ↔ eval [] last cs=true := by
  rw [timed _ _ _ (by omega) (by omega)]
  cases eval [] last cs <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
