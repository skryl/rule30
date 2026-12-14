import Rule30.QuickLibraryPulseLoopGate
import Rule30.QuickLibraryPulseLoopEncoding
import Rule30.Cascade

/-!
Simultaneously replay arbitrarily many earlier probes on the very
same orbit. The observation times are sparse. They neither drive
the machine nor enter its input. Every restore covers the entire
old command and unbounded suffix.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop

theorem Late.resumes (a d v : Bool) (k : Nat) :
    Ready (run (Late.changed a d v) (52*k)) (scanner k) (tape scanner (k+1))
      (control scanner (Late.replace v (Late.state a d)) k)
      (word scanner (Late.replace v (Late.state a d)) k) := by
  have same : Cyclic scanner 0 110 := fun _ _ => rfl
  have h := (Late.comparison a d v).2.2.2 0
  rw [Late.changed,show tape scanner 110=tape scanner 0 from same.tape]
  exact running scanner h _

theorem Late.reports (a d : Bool) :
    (alarm.fires (run (Late.row a d) 5720) ↔ a=true) ∧
    (alarm.fires (run (Late.row a d) 5772) ↔ a=false ∧ d=true) := by
  have u := running scanner (Late.register a d) 110
  have v := running scanner (Late.register a d) 111
  have z := (Late.two_reads a d).2.2.2.2
  have first := u.control.symm.trans z.1
  have second := v.control.symm.trans z.2.2.2.2
  exact ⟨u.report.trans (by rw [first];simp [scanner]),
    v.report.trans (by rw [second];simp [scanner])⟩

namespace Archive

/-- Index a sparse sequence of ordinary issues by visit number. -/
def issue (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => issue r n + 2^(r+53+52*issue r n)

def tick (r n : Nat) := 52*issue r n
def offset (r i n : Nat) : Int := ↑(tick r n)-↑(tick r i)

variable {r i j n : Nat} {x : Row}

theorem gap (r n : Nat) :
    tick r (n+1)=tick r n+52*2^(r+53+tick r n) := by
  rw [tick,issue,Nat.mul_add]
  rfl

theorem distance (r : Nat) (lt : i<j) : tick r i+208≤tick r j := by
  induction lt with
  | refl =>
    have l := Nat.pow_le_pow_right (show 0<2 by decide) (by omega : 2≤r+53+tick r i)
    rw [gap]
    omega
  | @step j _ ih => rw [gap];omega

theorem separated (r n : Nat) (lt : i<j) :
    offset r j n+52<offset r i n-52 := by
  have d := distance r lt
  unfold offset
  omega

private theorem repeatable (blank : ∀ j : Int, ↑r<j → x j=false)
    (t k m : Nat) (z : Int) (small : ↑r+↑t-z<↑m) :
    run x (t+k*2^m) (z+↑(k*2^m:Nat))=run x t z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := Cascade.prefix_period x r blank m (t+k*2^m) (↑r+↑t-z) small
    unfold Cascade.frame at a
    rw [Nat.succ_mul,←Nat.add_assoc]
    rw [show (r:Int)+↑(t+k*2^m+2^m:Nat)-(↑r+↑t-z)=z+↑(k*2^m+2^m:Nat) by omega,
      show (r:Int)+↑(t+k*2^m:Nat)-(↑r+↑t-z)=z+↑(k*2^m:Nat) by omega] at a
    exact a.trans ih

theorem restored (blank : ∀ j : Int, ↑r<j → x j=false) (le : i≤n)
    (t : Nat) (z : Int) (low : -52+↑t≤z) :
    run x (tick r n+t) (offset r i n+z)=run x (tick r i+t) z := by
  induction le with
  | refl => simp [offset]
  | @step n le ih =>
    have l : tick r i≤tick r n := by
      rcases Nat.eq_or_lt_of_le le with e|lt
      · simp [e]
      have h := distance r lt
      omega
    have q := repeatable blank (tick r n+t) 52 (r+53+tick r n) (offset r i n+z)
      (by unfold offset;omega)
    rw [show tick r (n+1)+t=tick r n+t+52*2^(r+53+tick r n) by rw [gap];omega,
        show offset r i (n+1)+z=offset r i n+z+↑(52*2^(r+53+tick r n):Nat) by
          unfold offset;rw [gap];omega]
    exact q.trans ih

theorem blank (s : Script) (w : Nat) : ∀ j : Int, ↑w.log2<j → start s w j=false := by
  intro j hi
  rw [start,seed,if_neg (by omega)]
  exact Watched.short _ _ (by omega)

/-- At a common later time all the earlier observations are real
cells. This covers the register and every remaining memory site. -/
theorem records (s : Script) (w : Nat) (le : i≤n) (z : Int) (lo : -52≤z) :
    run (start s w) (tick w.log2 n) (offset w.log2 i n+z)=
      run (start s w) (tick w.log2 i) z :=
  restored (blank s w) le 0 z lo

theorem parallel {w : Nat} {b : Bool} (h : Reg b w) (le : i≤n) :
    let x := start scanner w
    let t := tick w.log2 n
    let p := offset w.log2 i n
    run x (t+26) (p+2)=(!run x t (p+2) && run x (t+12) (p+10)) ∧
    run x (t+39) (p+2)=(!run x (t+26) (p+2)) ∧
    run x (t+52) (p+2)=run x (t+26) (p+2) := by
  simp only
  rw [records scanner w le 2 (by decide),
    restored (blank scanner w) le 12 10 (by decide),
    restored (blank scanner w) le 26 2 (by decide),
    restored (blank scanner w) le 39 2 (by decide),
    restored (blank scanner w) le 52 2 (by decide)]
  exact feedback scanner h (issue _ i) rfl

end Archive
end Rule30.Quick.Seven.Library.Pulse.Loop
