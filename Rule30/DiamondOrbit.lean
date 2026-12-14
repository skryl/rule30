import Rule30.DiamondSeed

/-!
An ordinary orbit. At every step the entire unread bank is still at
its original rays with its original raw bits. The current pair is
written, rewritten and read into the next controller.
-/
namespace Rule30.Diamond
open Diagonal.Packets
open Ground (right)

def eval (p : Program) (c : Bool) : Nat → Bool
  | 0 => c
  | n+1 => act (p n) (eval p c n)

def skip (p : Program) (n : Nat) : Program := fun i => p (i+n)

variable {r : Row} {j : Int} {c : Bool} {p : Program}

theorem along (h : Ready r j c p) (k : Nat) :
    Ready (run r (clock k)) (j+index k) (eval p c k) (skip p k) := by
  induction k with
  | zero => simpa [clock,index,eval,skip,run] using h
  | succ k ih =>
    have a := next ih
    rw [eval,show clock (k+1)=clock k+288 by unfold clock;omega,
      run_add,show j+index (k+1)=j+index k-148 by unfold index;omega]
    rw [show skip p k 0=p k by simp [skip],show (fun i => skip p k (i+1))=
      skip p (k+1) by funext i;unfold skip;congr 1;omega] at a
    exact a

theorem orbit (p : Program) (c : Bool) (k : Nat) :
    Ready (run (seed p c) (clock k)) (index k) (eval p c k) (skip p k) := by
  simpa only [Int.zero_add] using along (init p c) k

theorem position (k : Nat) : index k=ray k+clock k := by
  unfold index ray clock;omega

theorem untouched (p : Program) (c : Bool) (k i : Nat) (le : k≤i) :
    right (seed p c) (clock k) (ray i-89)=(p i).1 ∧
    right (seed p c) (clock k) (ray i-1)=(p i).2 := by
  have a := inputs (orbit p c k) (i-k)
  rw [skip,Nat.sub_add_cancel le,
    show index k-436*↑(i-k:Nat)-89=ray i-89+clock k by unfold index ray clock;omega,
    show index k-436*↑(i-k:Nat)-1=ray i-1+clock k by unfold index ray clock;omega] at a
  exact a

structure Step (r : Row) (t : Nat) (i : Int) (c : Bool) (d : Data) : Prop where
  control : right r t (i+73)=c
  low : right r t (i-89)=d.1
  high : right r t (i-1)=d.2
  oldLow : right r (t+47) (i-89)=(!d.1)
  oldHigh : right r (t+47) (i-1)=(!d.2)
  steer : right r (t+47) i=c
  guard : right r (t+47) (i+1)=false
  toggled : right r (t+48) (i-89)=d.1
  command : right r (t+48) (i-1)=updated c d.2
  target : right r (t+109) (i-89)=rewrite c d.1 (updated c d.2)
  returnBit : right r (t+110) (i-89)=(!(rewrite c d.1 (updated c d.2)))
  result : right r (t+288) (i-363)=act d c

theorem effect {t : Nat} {i : Int} (h : Ready (run r t) (i+t) c p) :
    Step r t i c (p 0) := by
  obtain ⟨a,b⟩ := inputs h 0
  obtain ⟨d,e,f,g⟩ := old h
  obtain ⟨l,m⟩ := written h
  obtain ⟨n,q⟩ := ordinary h
  have s := read (next h)
  simp only [← run_add] at d e f g l m n q s
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold right
  · rw [show i+73+t=i+↑t+73 by omega,read h]
  · rw [show i-89+t=i+↑t-436*↑(0:Nat)-89 by omega,a]
  · rw [show i-1+t=i+↑t-436*↑(0:Nat)-1 by omega,b]
  · rw [show i-89+↑(t+47:Nat)=i+↑t-42 by omega,d]
  · rw [show i-1+↑(t+47:Nat)=i+↑t+46 by omega,e]
  · rw [show i+↑(t+47:Nat)=i+↑t+47 by omega,f]
  · rw [show i+1+↑(t+47:Nat)=i+↑t+48 by omega,g]
  · rw [show i-89+↑(t+48:Nat)=i+↑t-41 by omega,l]
  · rw [show i-1+↑(t+48:Nat)=i+↑t+47 by omega,m]
  · rw [show i-89+↑(t+109:Nat)=i+↑t+20 by omega,n]
  · rw [show i-89+↑(t+110:Nat)=i+↑t+21 by omega,q]
  · rw [show i-363+↑(t+288:Nat)=i+↑t-148+73 by omega,s]

theorem program (p : Program) (c : Bool) (k : Nat) :
    Step (seed p c) (clock k) (ray k) (eval p c k) (p k) := by
  have a := orbit p c k
  rw [position] at a
  simpa only [skip,Nat.zero_add] using effect a

theorem Step.transmit {t : Nat} {i : Int} {d : Data} (h : Step r t i c d) :
    let y := right r (t+48) (i-1)
    let u := right r (t+48) (i-89)
    let z := right r (t+110) (i-89)
    right r (t+109) (i-89)=rewrite c u y ∧
    right r (t+288) (i-363)=route c u z := by
  simp [h.command,h.toggled,h.target,h.returnBit,h.result,table]

end Rule30.Diamond
