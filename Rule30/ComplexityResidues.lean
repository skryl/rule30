import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioPhysical
import Rule30.Locality

/-!
Two linear-length projections onto the same time, site and fixed
template. Bit x occupies the instruction triple x00 for parity or
xx0 for counting modulo three. A final 000 block also covers the
empty input. No logic gates are needed to prepare the data cells.
-/
namespace Rule30.Complexity
open RingScan
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field.Pair.Trio
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false

variable {a b : Tape} {d e : Bool} {i j k m n r : Nat} {z : Int}

def weight (a : Tape) : Nat → Nat
  | 0 => 0
  | i+1 => weight a i+(a i).toNat

def modulus (d : Bool) := if d then 3 else 2

def tag (d : Bool) (i : Nat) : Mode :=
  if d then ⟨(2*i)%3,by omega⟩ else ⟨2*(i%2),by omega⟩

def word (d : Bool) (a : Tape) (n : Nat) : Tape := fun i =>
  if i/3<n ∧ (i%3=0 ∨ d=true ∧ i%3=1) then a (i/3) else false

theorem step (h : Nat) (b d : Bool) :
    output false false (output false (d && b) (output false b (tag d h)))=
      tag d (h+b.toNat) := by
  have small : ∀i : Fin 6, ∀b d : Bool,
      output false false (output false (d && b) (output false b (tag d i.val)))=
        tag d (i.val+b.toNat) := by decide
  have e (j : Nat) : tag d (h+j)=tag d (h%6+j) := by
    apply Fin.ext
    cases d <;> simp [tag] <;> omega
  rw [show tag d h=tag d (h%6) by simpa using e 0,e]
  exact small ⟨h%6,by omega⟩ b d

theorem triple (a : Tape) (i : Nat) :
    Stream.state false a (3*(i+1))=
    output false (a (3*i+2)) (output false (a (3*i+1))
      (output false (a (3*i)) (Stream.state false a (3*i)))) := by
  rw [Nat.mul_succ,Stream.state,Stream.state,Stream.state]

theorem initialSteps (a : Tape) (d : Bool) (l : i≤n) :
    Stream.state false (word d a n) (3*i)=tag d (weight a i) := by
  induction i with
  | zero => cases d <;> rfl
  | succ i ih =>
    rw [triple,ih (by omega),weight,←step]
    have h : word d a n (3*i)=a i := by
      simp [word,show 3*i/3=i by omega,show 3*i%3=0 by omega,show i<n by omega]
    have u : word d a n (3*i+1)=(d && a i) := by
      cases d <;> simp [word,show (3*i+1)/3=i by omega,
        show (3*i+1)%3=1 by omega,show i<n by omega]
    have v : word d a n (3*i+2)=false := if_neg (by omega)
    rw [h,u,v]

theorem finalState (a : Tape) (d : Bool) (n : Nat) :
    Stream.state false (word d a n) (3*(n+1))=tag d (weight a n) := by
  have h : ∀s : Mode,output false false (output false false (output false false s))=s := by decide
  have u (i : Nat) (l : 3*n≤i) : word d a n i=false := if_neg (by omega)
  rw [triple,initialSteps a d (Nat.le_refl n),u _ (by omega),u _ (by omega),u _ (by omega),h]

def time (n : Nat) := 432*n+430
def position (n : Nat) : Int := -204*↑n-221

theorem uncounted (a : Tape) (j : Nat) : Stream.count false a j=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Stream.count,ih];rfl

theorem detect (a : Tape) (d : Bool) (n : Nat) :
    run (Stream.install false (word d a n)) (time n) (position n)=
      decide (weight a n%modulus d≠0) := by
  have r := congrArg Prod.fst (Stream.result false (word d a n) (3*(n+1)) (by omega))
  simp only [Prod.fst, Stream.sample,Stream.arrival,uncounted,Stream.clock,Stream.port,
    rate,width,if_false,Bool.false_eq_true,finalState] at r
  rw [show 12*12*(3*(n+1))+12*0+6-8=time n by unfold time;omega,
    show (↑(time n):Int)-↑(16+212*(3*(n+1))-1:Nat)=position n by
      unfold time position;omega] at r
  rw [r]
  apply decide_eq_decide.mpr
  cases d <;> simp [tag,modulus,Fin.ext_iff] <;> omega

end Rule30.Complexity
