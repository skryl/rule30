import Rule30.Quad.GliderGuardPhase

/-! A single-site experiment exchanges the effect of an increment and
a decrement on the entire remaining alarm language. The ordinary
trajectory used by the detector never edits a cell. -/
namespace Rule30.Quad.Glider.Guard
open Ruler (frame add)
open Packet Choice

def branch (b : Bool) : Op := if b then .dec else .inc
def program (b : Bool) (w : Program) : Program := .inc::branch b::w
def reserve (b : Bool) := if b then 0 else 2

theorem tailOp (b : Bool) (w : Program) (n : Nat) :
    opcode (program b w) (n+2)=opcode w n := by simp [program,opcode]

theorem tailCode (b : Bool) (w : Program) :
    drop (code (program b w)) 4=code w := by
  funext i
  rw [drop,code,code,show (4+i)/2=i/2+2 by omega,tailOp,
    Op.card,Op.card,show (4+i)%2=i%2 by omega]

theorem prefixOne (b : Bool) (w : Program) :
    balance (program b w) 1=1 ∧ (opcode (program b w) 1)=branch b := by
  rw [advance,initial]
  exact ⟨by change (0 : Int)+1=1;decide,rfl⟩

theorem tailBalance (b : Bool) (w : Program) (n : Nat) :
    balance (program b w) (n+2)=balance w n + ↑(reserve b) := by
  induction n with
  | zero =>
    rw [advance,(prefixOne b w).1,(prefixOne b w).2,initial]
    cases b <;> decide
  | succ n h =>
    rw [show n+1+2=n+2+1 by omega,advance,h,tailOp,advance w]
    omega

theorem prefixQuiet (b : Bool) (w : Program) (n : Nat) (h : n<2) :
    pulse (seed (program b w)) n=false ∧ ¬request (program b w) n := by
  have a : 0≤balance (program b w) n ∧ ¬request (program b w) n := by
    rw [request]
    rcases (show n=0 ∨ n=1 by omega) with e|e
    · rw [e,initial,show opcode (program b w) 0=.inc by rfl]
      decide
    rw [e,(prefixOne b w).1]
    simp
  exact ⟨Bool.eq_false_iff.mpr (mt (sample_iff _ _ a.1).mp a.2),a.2⟩

theorem when (b : Bool) (w : Program) : launchAt (program b w) 1+34=16416 := by
  have g := launch (program b w) 1
  rw [(prefixOne b w).1] at g
  unfold launchAt
  omega

def changed (b : Bool) (w : Program) := undoAt (program b w) 1
def experiment (b : Bool) (w : Program) (n : Nat) :=
  if tick n<16416 then pulse (seed (program b w)) n
  else run (changed b w) (tick n-16416) (point n-16416)

theorem altered (b : Bool) (w : Program) :
    let k : Int := if b then -4898 else -4910
    let x := seed (program b w)
    let y := changed b w
    run x 16416 k=b ∧ y (k-16416)=(!b) ∧
    (∀ i,i≠k → y (i-16416)=run x 16416 i) ∧
    run x 16417 k=true ∧ run y 1 (k-16416)=false := by
  have g := single (program b w) 1
  dsimp only at g ⊢
  rw [when,(prefixOne b w).2,address_eq] at g
  have v : (branch b).check=b := by cases b <;> rfl
  rw [v] at g
  let k : Int := if b then -4898 else -4910
  have eq : (if b then ray 1-29 else ray 1-41)=k-16416 := by cases b <;> decide
  rw [eq,←add] at g
  unfold changed
  refine ⟨?_,g.2.1,?_,?_,?_⟩
  · have a := g.1
    rw [frame,show k-16416+↑(16416:Nat)=k by omega] at a
    exact a
  · intro i e
    have a := g.2.2.1 (i-16416) (by unfold k;omega)
    rw [frame,show i-16416+↑(16416:Nat)=i by omega] at a
    exact a
  · have a := g.2.2.2.1
    rw [frame,show k-16416-1+↑(16416+1:Nat)=k by omega] at a
    exact a
  have a := g.2.2.2.2
  rw [frame,show k-16416-1+↑(1:Nat)=k-16416 by omega] at a
  exact a

theorem restart (b : Bool) (w : Program) :
    Machine (frame (changed b w) (12028+46*reserve (!b))) (-37064) (!b) (code w) := by
  have h := (next (program b w) 1).2
  rw [(prefixOne b w).2,show 2*(1+1)=4 by decide,tailCode] at h
  have a : span (!(branch b).check) (branch b).vary-2148=12028+46*reserve (!b) := by
    cases b <;> decide
  rw [a,show ((!(branch b).check) ^^ (branch b).vary)=(!b) by cases b <;> rfl] at h
  exact h

theorem simulates (b : Bool) (w : Program) :
    Faithful (program (!b) w) (experiment b w) := by
  intro n g
  by_cases early : n<2
  · rw [experiment,if_pos (by unfold tick;omega),(prefixQuiet b w n early).1]
    exact iff_of_false (by decide) (prefixQuiet (!b) w n early).2
  obtain ⟨i,rfl⟩ : ∃ i,n=i+2 := ⟨n-2,by omega⟩
  rw [tailBalance] at g
  have h : reserve (!b)≤2 := by cases b <;> decide
  have z := shifted (restart b w) i (reserve (!b)) h g
  rw [←add,show 12028+46*reserve (!b)+(tick i-46*reserve (!b))=tick (i+2)-16416 by
    unfold tick;omega,frame,
    show bus (-37064) (2*i)-29+↑(tick (i+2)-16416)=point (i+2)-16416 by
      unfold point bus site tick;omega] at z
  rw [experiment,if_neg (by unfold tick;omega),z,request,tailBalance,tailOp,Bool.and_eq_true,
    beq_iff_eq,and_comm]

theorem redirect (b : Bool) (w : Program) :
    (∃ n,experiment b w n=true) ↔ alarm (seed (program (!b) w)) := by
  rw [(simulates b w).detects,detects]

end Rule30.Quad.Glider.Guard
