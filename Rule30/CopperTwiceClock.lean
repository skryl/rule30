import Rule30.CopperTwiceTime

/-! A common physical rank-four tap for both inputs. The appendant
lengths are the fixed Binary reader shape for the chosen program.
The appendant symbols are the actual header cells. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Queue.Tower.Sentry.Canal
open Watched.Control.Motion.Vault (Ray.walk)

def west (n : Nat) : Int := 0-41*↑(date n)
def roof (n : Nat) := pin n+7

theorem left (n : Nat) (b : Bool) : Lower (start n b) (west n) 4 := by
  have z : Lower (run (base n) (date n)) 0 4 := by rw [restored];exact prepared.1
  intro i
  rw [start,if_neg (by unfold west pin;omega)]
  exact rewound z i

theorem crown (n : Nat) (b : Bool) : Top (start n b) (roof n) 1 := by
  have u := (header n b).higher 7
  rw [show rays b>>>7=1 by cases b <;> decide] at u
  exact u

private theorem walkAdd (z t u : Nat) : Ray.walk z (t+u)=Ray.walk (Ray.walk z t) u := by
  induction u with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,Ray.walk,ih,Ray.walk]

theorem toggle (b : Bool) (p : Nat) (e : p%2=1) :
    Ray.walk (rays b) (p*2^4)=rays b ^^^ 1 := by
  have a (n : Nat) : Ray.walk (rays b) (n*32)=rays b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_mul,walkAdd,ih]
      cases b <;> decide +kernel
  rw [show p*2^4=p/2*32+16 by omega,walkAdd,a]
  cases b <;> decide +kernel

variable (q : Setup) (b : Bool)

private theorem dyadic (j : Nat) : q.stride*2^j%13≠0 := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.mul_one,q.phase];decide
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

def sender : Queue.Fast.Clock where
  x := start q.wait b
  d := roof q.wait
  P := q.stride
  E := Queue.Binary.age 0 (input b)
  B := fun j => locate (start q.wait b) (roof q.wait) (west q.wait) (q.stride*2^j)
  H := by
    have c : ∀ p, Ray.walk 1 p=1 := by
      intro p
      induction p with
      | zero => rfl
      | succ p ih => rw [Ray.walk,ih];rfl
    intro i l
    exact (crown q.wait b).returns (k:=0) (by rw [c]) i (by omega)
  L := fun j => found (left q.wait b) (by unfold west roof pin;omega) (dyadic q j)

theorem tap : (sender q b).tap 4=pin q.wait :=
  (sender q b).locate (header q.wait b) 4 (toggle b q.stride q.odd)

theorem rawProgram (m : Nat) : Queue.Fast.raw (program m)=block m := by
  simp [Queue.Fast.raw,program,List.ofFn_succ]

theorem shape (m : Nat) : Queue.Fast.shape (program m)=[length m,0] := by
  simp [Queue.Fast.shape,program,List.ofFn_succ,count]

theorem loaded : Queue.Binary.Loaded (sender q b) (program q.m) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,rawProgram,count]
  change (List.ofFn fun i : Fin (length q.m) =>
    start q.wait b (roof q.wait+↑i.val))=block q.m
  apply List.ext_getElem
  · rw [List.length_ofFn,count]
  intro i l h
  rw [List.getElem_ofFn,crown]
  cases i with
  | zero => simp [block]
  | succ i =>
    rw [Nat.testBit_lt_two_pow (show 1<2^(i+1) by
      rw [Nat.pow_succ];have := Nat.two_pow_pos i;omega)]
    cases i <;> simp [block,zeros]

end Rule30.Copper.Twice
