import Rule30.QuickStopCadenceDuplexVerdict
import Rule30.QuickStopBeatPhase

/-! Every live lap returns the entire moving suffix. Swapping a later generated bit still produces a readable terminal state in 33 ticks. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare (Copy.flip)
open Watched.Control.Motion.Vault.Ray (walk)

def base := board false true
def time (n : Nat) := 352*n+44
def site (n : Nat) : Int := 53+↑(time n)
def swap (n : Nat) := Copy.flip (run base (time n)) (site n)
def watch (n t : Nat) := if t<time n then run base t else run (swap n) (t-time n)

theorem repeated (n : Nat) : Top (run base (352*n)) (53+↑(352*n:Nat)) 0x507 := by
  induction n with
  | zero => exact upper false true
  | succ n ih =>
    have h := shifted ih 352
    rw [show walk 0x507 352=0x507 by decide +kernel,←run_add] at h
    rw [Nat.mul_succ,Int.natCast_add,←Int.add_assoc]
    exact h

theorem pulses (n : Nat) :
    date base 53 (3*n)=352*n ∧ date base 53 (3*n+1)=352*n+11 ∧
    date base 53 (3*n+2)=time n ∧ date base 53 (3*n+3)=352*(n+1) := by
  have go (n j : Nat) (e : date base 53 j=352*n) :
      date base 53 (j+1)=352*n+11 ∧ date base 53 (j+2)=time n ∧
      date base 53 (j+3)=352*(n+1) := by
    have point (d : Nat) : contact base 53 (352*n+d)=packed (walk 0x507 d) := by
      rw [contact,run_add,Int.natCast_add,←Int.add_assoc]
      exact read_top (shifted (repeated n) d)
    have q : contact base 53 (352*n)=packed 0x507 := read_top (repeated n)
    have a : date base 53 (j+1)=352*n+11 := by rw [date,e,q];rfl
    have b : date base 53 (j+2)=time n := by
      rw [date,a,point,show width (packed (walk 0x507 11))=33 by decide +kernel]
      unfold time;omega
    refine ⟨a,b,?_⟩
    rw [date,b,time,point,show width (packed (walk 0x507 44))=308 by decide +kernel]
    omega
  have r (k : Nat) : date base 53 (3*k)=352*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ]
      exact (go k _ ih).2.2
  exact ⟨r n,go n _ (r n)⟩

theorem reset (n : Nat) : Top (run base (time n)) (site n) 0x511 := by
  rw [time,run_add,site,time,Int.natCast_add,←Int.add_assoc]
  have h := shifted (repeated n) 44
  rw [show walk 0x507 44=0x511 by decide +kernel] at h
  exact h

theorem altered (n : Nat) : Top (swap n) (site n) 0x510 := by
  intro i
  rw [swap,Copy.flip,reset n i,show (0x510:Nat)=0x511 ^^^ 1 by decide,Nat.testBit_xor]
  cases i with
  | zero => simp
  | succ j =>
    rw [if_neg (by omega),Nat.testBit_lt_two_pow
      (by have := Nat.lt_two_pow_self (n:=j+1);omega : 1<2^(j+1)),Bool.xor_false]

theorem switched (n : Nat) :
    Rel (swap n) (site n) (singleton false) ∧ date (swap n) (site n) 1=33 ∧
    CTS.halted (CTS.next (singleton false)) := by
  refine ⟨⟨8,altered n,eq_cfg (by decide +kernel)⟩,?_,rfl⟩
  rw [date,date,contact,run,Int.natCast_zero,Int.add_zero,read_top (altered n)]
  decide

theorem onBeat (a b : Bool) (n : Nat) (h : before (start a b) n)
    (l : 11≤date (board a b) 53 n) :
    Beat.phaseTest (board a b) (date (board a b) 53 n) := by
  apply (Beat.phase l _).mpr (aligned a b n)
  intro t e
  by_cases v : a=true ∨ b=false
  · apply (finish v).1
    have u : n≤commands a b := Nat.le_of_not_lt (fun p => h _ p (stopped v).2.1)
    have m : ∀ a b : Bool,a=true ∨ b=false → ∀ j : Fin (commands a b+1),
        schedule a b j.val<empty a b+lag a := by decide +kernel
    rw [schedule_eq] at e
    exact Nat.lt_trans e (m a b v ⟨n,by omega⟩)
  have w : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
  rw [w.1,w.2]
  exact silent t

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
