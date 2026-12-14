import Rule30.RulerReturn
import Rule30.PhaseBranch
import Rule30.Polynomial

/-!
A programmed arithmetic predicate supplies a recurring input to every
unbounded gate. Its geometry and launch schedule are independent of the
signed score. The right prefix recurrence bound can be exponential.
-/
namespace Rule30.Ruler.Arithmetic
open Packet
open Weighted (Op Q cells Ready code pad)
open Memory (branch arrival edge distance)
open Logic (sample align output update)

def start (m : Int) (n : Nat) := edge m n-326
def length (m : Int) (n : Nat) := (689+10432*↑n-start m n).toNat
def encode (m : Int) (u : List Op) : Row := fun j =>
  branch m u [2] (j+start m u.length)
def delay (m : Int) (n : Nat) := 32*((ZeroTest.base n:Int)+↑(distance m n)-m).toNat+18
def period (m : Int) (n : Nat) := (delay m n+1)*2^(length m n)

variable {u : List Op} {n : Nat} {h : Int}

theorem finite (m : Int) (e : Square.Effect u 1 1 n h) :
    (∀ j < 0, encode m u j = background j) ∧
    (∀ j ≥ (length m n:Int), encode m u j = false) := by
  have a := Memory.tails m e [2]
  dsimp only at a
  rw [show cells [2]=326 by rfl] at a
  constructor
  · intro j hj
    rw [encode,e.length,start,a.1 _ (by omega)]
    congr 1
    omega
  · intro j hj
    rw [encode,e.length]
    unfold length at hj
    exact a.2 _ (by omega)

theorem reset (m : Int) (e : Square.Effect u 1 1 n h) :
    ∀ j ≥ 0, frame (encode m u) (12*period m n) j = encode m u j := by
  let s := (length m n:Int)-1
  let p := 12*(delay m n+1)
  have blank (j : Int) (hj : s < j) : encode m u j = false :=
    (finite m e).2 _ (by unfold s at hj; omega)
  have tail (k : Int) (hk : k < 0) :
      Cascade.frame (encode m u) s (0+p) k = Cascade.frame (encode m u) s 0 k := by
    rw [Cascade.ahead _ _ blank _ _ hk,Cascade.ahead _ _ blank _ _ hk]
  intro j hj
  have z := Cascade.repeat_from_tail _ _ _ _ tail (length m n) 0
    (s-j) (by unfold s;omega)
  simp only [Cascade.frame,Nat.zero_add,run,Int.natCast_zero,Int.add_zero] at z
  rw [frame,period,← Nat.mul_assoc]
  unfold p at z
  rwa [show s+↑(12*(delay m n+1)*2^length m n)-(s-j)=
      j+↑(12*(delay m n+1)*2^length m n) by omega,show s-(s-j)=j by omega] at z

private theorem translate (x : Row) (s : Int) (t : Nat) (j : Int) :
    run (fun i => x (i+s)) t j = run x t (j+s) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show j-1+s=j+s-1 by omega,
      show j+1+s=j+s+1 by omega]

theorem launch (m : Int) (e : Square.Effect u 1 1 n h) (pos : 0 ≤ m+h) :
    Ready (run (encode m u) (12*delay m n)) (↑(12*delay m n))
      (pulse (decide (m+h=0))) [] := by
  have a := Memory.execute m e pos [2]
  dsimp only at a
  have convert (z : Int) :
      Square.finish [2] (ZeroTest.bit z)=pulse (decide (z=0)) ∧
      Square.duration [2] (ZeroTest.bit z)=216 := by
    by_cases eq : z=0
    · rw [ZeroTest.bit,if_pos eq,decide_eq_true eq];decide +kernel
    rw [ZeroTest.bit,if_neg eq,decide_eq_false eq];decide +kernel
  rw [(convert _).1,(convert _).2,show cells [2]=326 by rfl,
    show arrival m n+216=12*delay m n by unfold arrival delay; omega] at a
  have tr (j : Int) : run (encode m u) (12*delay m n) j =
      run (branch m u [2]) (12*delay m n) (j+start m n) := by
    unfold encode
    rw [e.length,translate]
  constructor
  · intro k i hi
    rw [tr,a.tape k i hi]
    apply congrArg (run (branch m u [2]) (12*delay m n))
    unfold start; omega
  · intro i hi
    rw [tr,a.reg i hi]
    apply congrArg (run (branch m u [2]) (12*delay m n))
    unfold start; omega

def engine (m : Int) (e : Square.Effect u 1 1 n h) (pos : 0 ≤ m+h) : Engine where
  x := encode m u
  period := period m n
  delay := delay m n
  flag := decide (m+h=0)
  fast := by
    have : delay m n+1 ≤ period m n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  reset := reset m e
  left := by
    intro k i hi
    rw [(finite m e).1 _ (by omega),background]
    congr 1
    omega
  launch := launch m e pos

def machine (w : Polynomial.Inputs) (e : Polynomial.Expr) : Engine :=
  engine 0 (Polynomial.square_ok w e 1) (by
    rw [Int.zero_add]
    exact Polynomial.nonneg _)

theorem flag (w : Polynomial.Inputs) (e : Polynomial.Expr) :
    (machine w e).flag = decide (Polynomial.eval w e = 0) := by
  change decide (0+Polynomial.eval w e*Polynomial.eval w e=0) = _
  simp [Polynomial.zero]

theorem writes (w : Polynomial.Inputs) (e : Polynomial.Expr) (i k : Nat) :
    let a := machine w e
    let j := a.fromSite i
    let v := sample a i k
    frame a.x (output a i k) (j-1) =
      update (align a i) (decide (Polynomial.eval w e=0)) (v j) (v (j-1)) := by
  have p := (Logic.generated (machine w e) i k).1
  rw [flag] at p
  exact p

theorem probe (w : Polynomial.Inputs) (e : Polynomial.Expr) (i k : Nat) :
    let a := machine w e
    let t := a.spacing i*k+a.meet (a.tap i)
    run a.x t (site (a.tap i)+↑t) =
      (decide (Polynomial.eval w e=0) ^^ decide (k%2=1)) := by
  have p := (machine w e).xor_read i k
  rw [flag] at p
  exact p

end Rule30.Ruler.Arithmetic
