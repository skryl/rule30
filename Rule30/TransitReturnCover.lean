import Rule30.TransitReturnClosure
import Rule30.TransitReturnLength

/-!
Every finite returning exterior at a tick below 64 drives the entire
strip by a catalogued signal pair. The catalog bound counts pairs over
all these durations together. Distinct signal pairs may yield the same
table on a short strip.
-/
namespace Rule30.Transit.ReturnTrace.Catalog
open Arithmetic Time

variable {i j k p : Nat} {x y : X}

private theorem range_ok (s : check k i=true) (lt : j<count)
    (lo : i*2^k≤j) (hi : j<(i+1)*2^k) (d : Bool) : valid j d=true := by
  induction k generalizing i with
  | zero =>
    have e : i=j := by simp at lo hi;omega
    rw [check,e,if_pos lt,Bool.and_eq_true] at s
    cases d
    · exact s.1
    exact s.2
  | succ k ih =>
    rw [check,Bool.and_eq_true] at s
    have eq (m : Nat) : m*2^(k+1)=m*2*2^k := by
      rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    rw [eq] at lo hi
    by_cases h : j<(i*2+1)*2^k
    · exact ih s.1 lo h
    apply ih s.2 (by omega)
    rw [show i*2+1+1=(i+1)*2 by omega]
    exact hi

theorem valid_at (lt : i<count) (d : Bool) : valid i d=true :=
  range_ok verified lt (by simp) (by unfold count at lt;omega) d

def Traces (i p : Nat) (x : X) :=
  ticks i=p ∧ ∀ t, t<p → low x t=(a i).testBit t ∧ gate x t=(b i).testBit t

theorem Traces.extend (h : Traces i p (tail x)) (lt : i<count) (r : steps x p=x) :
    child i (x.val 0)<count ∧ Traces (child i (x.val 0)) p x := by
  let d := x.val 0
  let s := prediction i d
  have v := valid_at lt d
  simp only [valid,decide_eq_true_eq,h.1] at v
  have low_bit (t : Nat) (le : t≤p) : low x t = s.testBit t := by
    induction t with
    | zero => exact v.1.symm
    | succ t ih =>
      have z := congrArg (fun u : Nat => u.testBit t) v.2.1
      simp only [Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_xor,
        Plan.Packed.ones_bit,decide_eq_true (show t<p from le),Bool.and_true,Nat.add_comm 1 t] at z
      rw [gate_tail,ih (by omega),(h.2 _ le).2]
      exact z.symm
  have e := (low_bit p (Nat.le_refl _)).symm
  rw [low,r] at e
  obtain ⟨u,q,l,m⟩ := v.2.2 e
  refine ⟨u,q,fun t ht => ?_⟩
  rw [gate_read,low_bit _ (by omega),(h.2 _ ht).1,l,m]
  simp only [Nat.testBit_and,Nat.testBit_or,Plan.Packed.ones_bit,decide_eq_true ht,Bool.and_true]
  exact ⟨rfl,rfl⟩

theorem cover (lt : p<64) (r : steps x p=x) : ∃ i, i<count ∧ Traces i p x := by
  obtain ⟨n,s⟩ := x.property
  induction n generalizing x with
  | zero =>
    obtain ⟨v,q,u⟩ := roots ⟨p,lt⟩
    have one : steps x 1=x := support_period x 0 s
    refine ⟨p,by unfold count;omega,v,fun t _ => ?_⟩
    simp only [gate,low,high,periodic_at one t (by decide),Nat.mod_one,steps,
      s _ (Nat.zero_le _),q,u,Nat.zero_testBit]
    simp
  | succ n ih =>
    have w : Short x (n+1) := s
    obtain ⟨i,u,v⟩ := ih (return_tail r) w.tail
    exact ⟨_,v.extend u r⟩

theorem same {q : Nat} (u : Traces i p x) (v : Traces i q y) :
    scan (path x p) = scan (path y q) := by
  have e := u.1.symm.trans v.1
  subst q
  apply Match.scan_eq
  intro t lt
  exact ⟨(u.2 t lt).1.trans (v.2 t lt).1.symm,(u.2 t lt).2.trans (v.2 t lt).2.symm⟩

end Rule30.Transit.ReturnTrace.Catalog
