import Rule30.DoubleTapePentSavedFold

/-!
The previous raw sum and (optionally complemented) carry are the
next full adder's two live operands. The two editable sites can be
chosen independently on every round. A constant digit and feedback
polarity already suffice for a three-cycle of the operand pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved.Adder
open Two.Feedback.Five.Save (Fold Bits)
set_option Elab.async false

abbrev Script := Nat → Fold
abbrev Edits := Nat → Bool × Bool

def program (p : Script) : Stream := fun i => loop (p i)
def row (p : Script) (v : Bits) := Stream.input (program p) (phase v)
def none : Edits := fun _ => (false,false)
def trace (x : Row) (a : Edits) : Nat → Row
  | 0 => x
  | i+1 => run (changed (trace x a i) (a i).1 (a i).2) 7463
def eval (p : Script) (v : Bits) (a : Edits) : Nat → Bits
  | 0 => v
  | i+1 => (p i).update (eval p v a i) (a i).1 (a i).2

theorem natural (x : Row) (i : Nat) : trace x none i=run x (8245*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [trace,ih,none,normal,←run_add,←run_add,Nat.mul_succ]

theorem clock (p : Script) (i : Nat) : Stream.clock (program p) i=8245*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,program,period,Nat.mul_succ]

theorem state (p : Script) (v : Bits) (i : Nat) :
    Stream.state (program p) (phase v) i=phase (eval p v none i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.state,ih,program,action,eval];rfl

variable {p : Script} {i n : Nat} {x y : Row} {v : Bits}

theorem prepared (h : Stream.Ready (program p) i x (phase v)) :
    Ready x (p i) (Stream.tape (program p) (i+1)) v := by
  have a := Stream.Ready.prepared (p:=program p) (i:=i) (x:=x) (s:=phase v) h
  exact ⟨a,h.2⟩

theorem execute (p : Script) (v : Bits) (a : Edits) (i : Nat) :
    Ready (trace (row p v) a i) (p i) (Stream.tape (program p) (i+1)) (eval p v a i) := by
  induction i with
  | zero => exact prepared (p:=p) (i:=0) (v:=v) (Stream.start _ _)
  | succ i ih =>
    have b := ih.changed (a i).1 (a i).2
    dsimp only at b
    rw [(ih.trace _ _).2] at b
    exact prepared (p:=p) (i:=i+1) (v:=eval p v a (i+1)) b

theorem reuse (p : Script) (v : Bits) (a : Edits) (i : Nat) :
    let z := trace (row p v) a i
    sample (trace (row p v) a (i+1))=observed z (a i).1 (a i).2 ∧
    observed z (a i).1 (a i).2=(p i).update (sample z) (a i).1 (a i).2 := by
  obtain ⟨b,c⟩ := (execute p v a i).trace (a i).1 (a i).2
  dsimp only
  rw [((execute p v a (i+1)).trace false false).1,c,b,eval]
  exact ⟨rfl,rfl⟩

theorem arithmetic (p : Script) (v : Bits) (i : Nat) :
    let z := run (row p v) (8245*i)
    let w := run (row p v) (8245*(i+1))
    sample w=write z ∧
    (sample w).lo.toNat+2*((sample w).hi ^^ run z 780 (-363)).toNat=
      (sample z).lo.toNat+(sample z).hi.toNat+(!(run z 637 (-297))).toNat := by
  have a := reuse p v none i
  have h := execute p v none i
  dsimp only at a ⊢
  rw [natural] at h
  rw [natural,natural,none,raw] at a
  obtain ⟨d,_,_,t⟩ := h.wires false
  change run (run (run (row p v) (8245*i)) 639) 141 (-363)=(p i).invert at t
  rw [←run_add] at t
  refine ⟨a.1,?_⟩
  rw [a.1,a.2,t,d]
  exact (p i).value _

theorem target (p : Script) (v : Bits) (go : Nat → Bits) :
    ∃ a : Edits, ∀ i, sample (trace (row p v) a (i+1))=go i := by
  let before : Nat → Bits := fun i => match i with | 0 => v | j+1 => go j
  let a : Edits := fun i =>
    ((p i).total (before i) ^^ (go i).lo,(p i).carry (before i) ^^ (p i).invert ^^ (go i).hi)
  have r (i : Nat) : sample (trace (row p v) a i)=before i := by
    induction i with
    | zero => exact ((execute p v a 0).trace false false).1
    | succ i ih =>
      obtain ⟨c,d⟩ := reuse p v a i
      rw [c,d,ih]
      change (p i).update (before i) _ _=go i
      have z (b k : Bool) : (b ^^ (b ^^ k))=k := by decide +revert +kernel
      simp only [Fold.update,a,z]
  exact ⟨a,fun i => r (i+1)⟩

theorem physical {r : Nat} (pos : 0<r) (rep : ∀ j, n≤j → p (j+r)=p j)
    (initial : List Bool → Bits) (w : List Bool) :
    (Stream.compile (program p) n r (phase ∘ initial)).row w=row p (initial w) := by
  have a : Stream.Repeats (program p) n r := ⟨pos,fun j l => congrArg loop (rep _ l)⟩
  exact a.built _ w

theorem fits (p : Script) (n : Nat) : Report.fits (program p) n := by
  intro i _
  rw [program,period]
  decide

theorem pulse (p : Script) (n : Nat) (v : Bits) (t : Nat) :
    Report.alarm.fires (run (Report.word (program p) n (phase v)) t) ↔
      t=8245*n+6566 ∧ (eval p v none n).value=0 := by
  rw [Report.exact_time (fits p n),Report.time,clock,state,phase_zero]

def constant : Script := fun _ => ⟨false,true⟩
def zero : Bits := ⟨false,false⟩
def cycle (i : Nat) : Bits := ⟨decide (i%3=2),decide (i%3≠0)⟩

theorem advance (i : Nat) : (constant i).next (cycle i)=cycle (i+1) := by
  have h : i%3=0 ∧ (i+1)%3=1 ∨ i%3=1 ∧ (i+1)%3=2 ∨ i%3=2 ∧ (i+1)%3=0 := by omega
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [cycle,cycle,a,b] <;> rfl

theorem counts (i : Nat) : eval constant zero none i=cycle i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [eval,ih,←advance i];rfl

def encoder := Stream.compile (program constant) 0 1 (fun _ => phase zero)

theorem autonomous (i : Nat) :
    let x := run (encoder.row []) (8245*i)
    sample x=cycle i ∧ write x=cycle (i+1) ∧ run x 637 (-297)=true ∧ run x 780 (-363)=true := by
  have a := physical (p:=constant) (n:=0) (r:=1) (by decide) (fun _ _ => rfl) (fun _ => zero) []
  change encoder.row []=row constant zero at a
  have h := execute constant zero none i
  rw [natural,counts] at h
  obtain ⟨d,_,_,t⟩ := h.wires false
  change run (run (run (row constant zero) (8245*i)) 639) 141 (-363)=true at t
  rw [←run_add] at t
  dsimp only
  rw [a,h.send.1,h.send.2.1,advance]
  exact ⟨rfl,rfl,by simpa [constant] using d,t⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved.Adder
