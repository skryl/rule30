import Rule30.GridRevisitPulse23Physical

/-!
A two-operand tile. Each pulse changes the internal phase while preserving
both operands. The unmodified count train supplies a common phase across
an arbitrary array of different operand pairs.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Logic
set_option maxHeartbeats 44000000
set_option maxRecDepth 24000

def word : Bool → Bool → Bool → Nat
  | false, false, false => 0xc7987ad9d8a297416552bb22ccd8e09734f2fe6871ed041cfd077ae1f1bca9d3b50553aabd63a614c3e56d2ab9554
  | false, false, true => 0xc7987ad9df40ae5ad74d436b8cf4b0d67f9ff38af0749741e97b7096e7ebb87baa0553aabd63a614c3e56d2ab9554
  | false, true, false => 0xc7987ad026a8b559aab09180e7e2f088008cfec89ca0378e1626239121d63a0fd2787bd8b01b4614c3e56d2ab9554
  | false, true, true => 0xc7987ad026a8b559aa0931ec0e4a83369f0955d79e2d877764928590a2df44af3d460df3a4e54614c3e56d2ab9554
  | true, false, false => 0xc7987ad026ad84154e512aa9bfcf258645eee41f5dc81eb4f9ef6081df675ba41137822abd63a614c3e56d2ab9554
  | true, false, true => 0xc7987ad026b0d7455326a96a812e48e636c6e85d08550ce54e6754e4d112178fe2fe3a2abd63a614c3e56d2ab9554
  | true, true, false => 0xc7987ad026a8b559aab0f21e98bf855e2aa21f593d9e42fc1aff8cce65b64250758db49c62955299a1a0f397ab20f
  | true, true, true => 0xc7987ad026a8b559aab0f21e98bf855e2aa06bcb921aafc17c235492e9e10a2260069db3fe16f1a5f9fc91dd432df

def tile (a b s : Bool) := (word a b s).testBit

private theorem transition (a b s : Bool) :
    walk clock (tile a b s) 372=clock ∧
    Repeat.manyBits clock (word a b (!s))%2^372=word a b s%2^372 := by
  cases a <;> cases b <;> cases s <;> decide +kernel

theorem toggle (a b s : Bool) (i : Fin 372) :
    fillTrace clock (tile a b (!s)) i.val=tile a b s i.val := by
  have e := congrArg (fun z : Nat => z.testBit i.val) (transition a b s).2
  simpa only [tile,Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using e

variable {x : Tape} {n j k : Nat} {a b s : Bool} {t : Trace} {u v : Bank.Data}

theorem clocked (h : At x n (train clock t k)) (w : Window x n 372 (tile a b s)) :
    At x (n+372) (train clock [] k) ∧
    Window (passes x (23*k)) n 372 (tile a b (Release.bit s k)) := by
  induction k generalizing x s with
  | zero => cases s <;> exact ⟨rfl,w⟩
  | succ k ih =>
    obtain ⟨g,q⟩ := At.take (a:=clock) (b:=train clock t k) h
    have f : At x (n+372) clock := (w.sweep g).trans (transition a b s).1
    obtain ⟨y,z⟩ := ih q (w.cycle g (toggle a b s))
    rw [Nat.mul_succ,Nat.add_comm (23*k),passes_add,Release.bit,TwentyThree.phase_succ]
    exact ⟨f.extend y,z⟩

def store (u v : Bank.Data) (s : Bool) : Tape := fun i =>
  tile (u (i/372)) (v (i/372)) s (i%372)

def odd (j : Nat) := j%2==1

theorem field (d : drop x n=store u v s) (i : Nat) :
    Window x (n+372*i) 372 (tile (u i) (v i) s) := by
  intro r l
  rw [Nat.add_assoc]
  change drop x n (372*i+r)=_
  rw [d,store,show (372*i+r)/372=i by omega,show (372*i+r)%372=r by omega]

theorem broadcast (h : Counts x n k) (d : drop x n=store u v false) (i : Nat) :
    At x (n+372*(i+1)) (train clock [] k) ∧
    Window (passes x (23*k)) (n+372*i) 372 (tile (u i) (v i) (odd k)) := by
  have fl : Release.bit false k=odd k := by simp [Release.bit,TwentyThree.phase,odd]
  induction i with
  | zero =>
    obtain ⟨m,t⟩ := h
    rw [←fl]
    exact clocked t (field d 0)
  | succ i ih =>
    rw [←fl,show n+372*(i+1+1)=n+372*(i+1)+372 by omega]
    exact clocked ih.1 (field d (i+1))

theorem update (h : Counts x n k) (d : drop x n=store u v false) :
    drop (passes x (23*k)) n=store u v (odd k) := by
  funext i
  have w := (broadcast h d (i/372)).2 (i%372) (by omega)
  rw [show n+372*(i/372)+i%372=n+i by omega] at w
  exact w

end Logic

end Rule30.Grid.Revisit.Pulse23
