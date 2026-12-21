import Rule30.BobbinRelayRailTwentyThreeParallelFieldReturnSteps
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfWire
import Rule30.BobbinRelayRailFifteenGrowthPlain

/-! A 14-ray clock tile corrects at least one more trit of the
preparation history. No hypothesis on the uncorrected part is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Shield
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 3600000

variable {x s : Tape} {n i j k : Nat} {u v : Trace}

theorem longer (x : Tape) (n : Nat) (u v : Trace) :
    walk (u++v) x n = walk u x n ++ walk v (Repeat.unscan u x) n := by
  have join (p q : Trace) (b : Bool) :
      Profile.cross (p++q) b=Profile.cross p b ++ Profile.cross q (Return.result p b) := by
    induction p generalizing b with
    | nil => rfl
    | cons a p ih =>
      rw [List.cons_append,Profile.cross,Profile.cross,Return.result,List.cons_append,ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,join,walk,walk,Return.output]

def pass (v : Trace) := walk v (raw false).testBit 14

theorem edge (q : Carry) : ∀r : Fin 12,
    pass (history.take r.val ++ [q]) = history.take (r.val+1) := by
  cases q <;> decide +kernel

theorem steady (v : Trace) : pass (history++v)=history++pass v := by
  have h := locked false
  rw [pass,longer,show walk history (raw false).testBit 14=history by decide +kernel,
    Profile.cover (n:=14) (Return.rest h) v]
  rfl

def clean : Nat → Trace → Trace
  | 0, v => v
  | n+1, v => pass (clean n v)

theorem length (n : Nat) (v : Trace) : (clean n v).length=v.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [clean,pass,Shift.span,ih]

theorem begin (n : Nat) (hn : n≤12) (v : Trace) (h : n≤v.length) :
    ∃w,clean n v=history.take n ++ w := by
  induction n with
  | zero => exact ⟨v,rfl⟩
  | succ n ih =>
    obtain ⟨w,p⟩ := ih (by omega) (by omega)
    have size := length n v
    rw [p,List.length_append,List.length_take] at size
    cases w with
    | nil => simp only [List.length_nil] at size;omega
    | cons q w =>
      rw [clean,p,show history.take n++q::w=(history.take n++[q])++w by simp,
        pass,longer,show walk (history.take n ++ [q]) (raw false).testBit 14 =
          history.take (n+1) from edge q ⟨n,hn⟩]
      exact ⟨_,rfl⟩

theorem units (n : Nat) (v : Trace) : clean n (history++v)=history++clean n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [clean,ih,steady,clean]

theorem total (a b : Nat) (v : Trace) : clean (a+b) v=clean b (clean a v) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,clean,ih,clean]

theorem clock (k : Nat) (v : Trace) (h : v.length=12*k) : clean (12*k) v=stack k := by
  induction k generalizing v with
  | zero =>
    rw [Nat.mul_zero] at h
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | succ k ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨u,e⟩ := begin 12 (by decide) v (by omega)
    rw [show history.take 12=history by rfl] at e
    have d := length 12 v
    rw [e,List.length_append,show history.length=12 by rfl] at d
    rw [Nat.mul_succ,Nat.add_comm,total,e,units,ih u (by omega)]
    rfl

end Field.Shield
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
