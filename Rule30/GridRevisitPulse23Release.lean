import Rule30.GridRevisitPulse23Command

/-!
A nondestructive two-state plate flips on every complete pulse. A single
raw cell is low on all earlier epochs and high on the matching parity
at the marker. Either initial parity can be selected in the raw word.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Release

def bits (b : Bool) : Nat := if b then 0x120f else 0x12df
def plate (b : Bool) := (bits b).testBit
def bit (b : Bool) (k : Nat) := TwentyThree.phase b k

theorem flip (b : Bool) (i : Fin 13) : fillTrace clock (plate (!b)) i.val=plate b i.val := by
  have v : Repeat.manyBits clock (bits (!b))%2^13=bits b%2^13 := by
    cases b <;> decide +kernel
  have e := congrArg (fun z : Nat => z.testBit i.val) v
  simpa only [plate,Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using e

variable {x : Tape} {n k j : Nat} {b : Bool}

theorem travel (h : Counts x n k) (w : Window x n 13 (plate b)) (l : j≤k) :
    Counts (passes x (23*j)) n (k-j) ∧
    Window (passes x (23*j)) n 13 (plate (bit b j)) := by
  induction j generalizing x k b with
  | zero =>
    cases b <;> exact ⟨h,w⟩
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨r,t⟩ := h
      obtain ⟨a,u⟩ := At.take (a:=clock) (b:=train clock (mark r) k) t
      rw [Nat.mul_succ,Nat.add_comm (23*j),passes_add,bit,TwentyThree.phase_succ,
        Nat.succ_sub_succ]
      exact ih (k:=k) ⟨r,u⟩ (w.cycle a (flip b)) (by omega)

theorem internal (h : Counts x n k) (w : Window x n 13 (plate b)) (l : j≤k) :
    passes x (23*j) (n+4)=(!bit b j) := by
  rw [(travel h w l).2 _ (by decide)]
  cases bit b j <;> rfl

def third (t : Trace) := match t with
  | _::_::q::_ => q.bit
  | _ => false

theorem raw (h : Counts x n k) (w : Window x n 13 (plate b)) :
    passes x 3 (n+12)=((k==0) && !b) := by
  have t : passes x 3 (n+12)=third (trace x (n+13) 3) := rfl
  obtain ⟨m,h⟩ := h
  rw [t]
  cases k with
  | zero =>
    rw [Twin.train,At,msize] at h
    rw [w.sweep h]
    exact (by decide +kernel : ∀v : Bool,∀r : Fin 3,
      third (walk (mark r) (plate v) 13)=(!v)) b m
  | succ k =>
    have a := (At.take (a:=clock) (b:=train clock (mark m) k) h).1
    have g := (At.take (a:=clock.take 3) (b:=clock.drop 3)
      (by rw [List.take_append_drop];exact a : At x n (clock.take 3++clock.drop 3))).1
    rw [w.sweep (k:=3) g]
    cases b <;> rfl

theorem gate (h : Counts x n k) (w : Window x n 13 (plate b)) (l : j≤k) :
    passes x (23*j+3) (n+12)=((j==k) && !bit b j) := by
  obtain ⟨r,t⟩ := travel h w l
  rw [passes_add,raw r t]
  rw [show (k-j==0)=(j==k) by by_cases z : j=k
                              · subst j;simp
                              rw [beq_eq_false_iff_ne.mpr z,beq_eq_false_iff_ne.mpr (by omega : k-j≠0)]]

theorem parity (h : Counts x n k) (w : Window x n 13 (plate b)) :
    passes x (23*k+3) (n+12)=(k%2==b.toNat) := by
  rw [gate h w (Nat.le_refl k)]
  cases b <;> rcases show k%2=0 ∨ k%2=1 by omega with p|p <;>
    simp [bit,TwentyThree.phase,p]

end Release

end Rule30.Grid.Revisit.Pulse23
