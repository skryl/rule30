import Rule30.PacketMotion

/-!
An intervention at an arbitrary checkpoint changes exactly one
literal Rule 30 site. Its entire diagonal is the one-bit substitution,
and all subsequent computations obey the same marker and boundary laws.
-/
namespace Rule30.Diagonal.Packets
open Sections (drop)

variable {r : Row} {s n : Nat} {x : Bool} {w : Stream}

theorem single (b : Blank r) (h : Frame (pairAt r s) n x w) (z : Bool) :
    Sweep.plant r s n (true,z) = Forward.put (run r (s+n)) (↑s-↑n) z := by
  have a := (frame_iff b s h.active.pos).mp h
  funext i
  rw [Sweep.plant,Forward.put]
  split
  · rename_i e
    rw [if_neg (by omega),e,border a]
  rfl

theorem written (b : Blank r) (h : Frame (pairAt r s) n x w) (z : Bool) :
    Sweep.branch r s n (true,z) s = edit (pairAt r s) n z := by
  funext i
  by_cases lo : i<n
  · simp only [Sweep.branch,Sweep.history,if_pos (show s+i<s+n by omega),edit,
      if_neg (Nat.ne_of_lt lo),pairAt]
  let j := i-n
  rw [show i=n+j by unfold j;omega,Sweep.later _ _ _ _ _ _ (by omega),single b h z,
      show s+(n+j)-(s+n)=j by omega,
      show (↑(s+(n+j)):Int)-2*(↑(n+j):Int)=↑s-↑n-↑j by omega]
  have a := Forward.replace ((frame_iff b s h.active.pos).mp h) z
  exact (diagonal a j).trans (congrFun (h.edit z).data j).symm

theorem resumed (b : Blank r) (h : Frame (pairAt r s) n x w) (z : Bool) (k : Nat) :
    Frame (Sweep.branch r s n (true,z) (s+84*k)) (n+228*k) (track w z k) (shift w k) := by
  rw [Sweep.continuous b,written b h]
  exact (h.edit z).forever k

theorem resumed_shape (b : Blank r) (h : Frame (pairAt r s) n x w)
    (z : Bool) {k : Nat} (pos : 0 < k) :
    Shape (Sweep.branch r s n (true,z) (s+84*k)) (n+228*k) (track w z k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Sweep.continuous b,written b h,Nat.mul_succ,Nat.mul_succ,Sweep.powers_add,
        ← Nat.add_assoc,track]
    have e := ((h.edit z).forever k).shape
    rwa [show shift w k 0 = w k by simp [shift]] at e

theorem resumed_boundary (b : Blank r) (h : Frame (pairAt r s) n x w)
    (z : Bool) {k m : Nat} (pos : 0 < k) (c : Cycle (shift w k) m) :
    Boundary (Sweep.branch r s n (true,z) (s+84*k)) (front (n+228*k) (track w z k)) :=
  ((resumed b h z k).last (resumed_shape b h z pos) c).boundary

theorem checkpoint (s : Bool) (w : Stream) (k : Nat) :
    Frame (pairAt (seed s w) (84*k)) (cut k) (track w s k) (shift w k) := by
  rw [physical]
  exact factor s w k

/-- One arbitrary switch on the period-one alternating program.
It moves every subsequent actual boundary four digits, even when
the switch comes arbitrarily late. -/
theorem persistent (z : Bool) (k l : Nat) (pos : 0<l) :
    let r := seed z alternate
    let x := track alternate z k
    let s := 84*k
    let n := cut k
    let d := (true,!x)
    let v := Sweep.branch r s n d
    let j := front (n+228*l) (track alternate x l)
    let j' := front (n+228*l) (track alternate (!x) l)
    Sweep.plant r s n d = Forward.put (run r (s+n)) (↑s-↑n) (!x) ∧
    (∀ a < s, v a = pairAt r a) ∧
    v s = edit (pairAt r s) n (!x) ∧
    Boundary (pairAt r (s+84*l)) j ∧ Boundary (v (s+84*l)) j' ∧
    (j+4=j' ∨ j'+4=j) := by
  dsimp only
  have h := checkpoint z alternate k
  have b := blank z alternate
  have c := alternate_cycle l
  have o := h.forever l
  rw [← Sweep.orbit b] at o
  have t : Shape (pairAt (seed z alternate) (84*k+84*l)) (cut k+228*l)
      (track alternate (track alternate z k) l) := by
    cases l with
    | zero => omega
    | succ l =>
      rw [Sweep.orbit b,Nat.mul_succ,Nat.mul_succ,Sweep.powers_add,← Nat.add_assoc,track]
      exact (h.forever l).shape
  refine ⟨single b h _,Sweep.prior _ _ _ _,written b h _,(o.last t c).boundary,
    resumed_boundary b h _ pos c,?_⟩
  rw [different]
  cases track alternate (track alternate z k) l <;> simp [front] <;> omega

end Rule30.Diagonal.Packets
