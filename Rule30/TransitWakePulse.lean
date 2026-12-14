import Rule30.TransitWakeGate

/-!
A pulse is simultaneously two physical cells and a Boolean function
of the lower raw word. Every arity has full mixed derivative one.
Fixing the other lower digits suitably gives a signed AND for any
specified two lower addresses. The output is already present before
the XOR write. All old target values and arbitrary further raw data
can coexist with each such gate instance.
-/
namespace Rule30.Transit.Wake
open Carrier (ray)
open Center (Edge)
open Arithmetic (Agree Tape)

def pulse (x : Row) (a : Int) (i t : Nat) := ray x t (tap x a i-2)

variable {x : Row} {a : Int} {i t u v : Nat}

theorem writes (e : Edge x a) (le : cost (2^i)≤t) :
    raw x a (t+1) i=(raw x a t i ^^ pulse x a i t) := by
  have r := (ready_after e le).write 0
  rw [start,← Carrier.add] at r
  exact r

theorem formula (e : Edge x a) (le : cost (2^i)≤t) :
    pulse x a i t=Lag.lookup (book x a) (book x a) i (raw x a t) := by
  have q := congrFun (Lag.advance.follows (digital e) t) i
  rw [Lag.advance,Lag.lookup.low _ _ i _ _ (settled e le),actual e le,
    actual e (show cost (2^i)≤t+1 by omega),writes e le,Bool.xor_right_inj] at q
  exact q.symm

theorem nonlinear (e : Edge x a) (lt : u<v) (hi : v<i) :
    ∃ aux l r z, ∀ b c (w : Tape) m start, i<m → ∃ t, start≤t ∧ ∀ k,
      let s := t+2^m*k
      Armed (ray x s) (2^i) (tap x a i) ∧
      Agree i (raw x a s) (Lag.branch aux u v b c) ∧
      (∀ j, i≤j → j<m → raw x a s j=w j) ∧
      pulse x a i s=(z ^^ ((b ^^ l) && (c ^^ r))) := by
  obtain ⟨aux,l,r,z,g⟩ := Lag.gate (Lag.lookup.odd (digital e) (digital e) i) lt hi
  refine ⟨aux,l,r,z,fun b c w m s big => ?_⟩
  let target : Tape := fun j => if j<i then Lag.branch aux u v b c j else w j
  let lo := cost (2^i)+2^i+1
  obtain ⟨t,h,eq⟩ := full e m (max s lo) target
  have a₀ : s≤t := Nat.le_trans (Nat.le_max_left ..) h
  have high : cost (2^i)+2^i<t := Nat.le_trans (Nat.le_max_right ..) h
  refine ⟨t,a₀,fun k => ?_⟩
  let q := t+2^m*k
  have pre : Agree i (raw x a q) (Lag.branch aux u v b c) := by
    intro j lt
    exact (eq _ _ (by omega)).trans (if_pos lt)
  have live : cost (2^i)+2^i<q := by unfold q;omega
  have pos := Nat.two_pow_pos i
  refine ⟨armed e live,pre,fun j lo top => ?_,?_⟩
  · exact (eq _ _ top).trans (if_neg (by omega))
  rw [formula e (show cost (2^i)≤q by omega),Lag.lookup.low _ _ _ _ _ pre,g]

theorem instructions (e : Edge x a) (hi : 2≤i) (b d : Bool) (w : Tape) (n start : Nat) :
    ∃ t, start≤t ∧ ∀ k,
      let s := t+2^(i+1+n)*k
      Armed (ray x s) (2^i) (tap x a i) ∧
      pulse x a i s=b ∧ raw x a s i=d ∧ raw x a (s+1) i=(d ^^ b) ∧
        ∀ j, j<n → raw x a s (i+1+j)=w j := by
  obtain ⟨_,l,r,z,g⟩ := nonlinear e (show 0<1 by decide) hi
  let y : Tape := fun j => if j=i then d else w (j-(i+1))
  obtain ⟨t,h,eq⟩ := g (!l) (b ^^ z ^^ r) y (i+1+n) start (by omega)
  refine ⟨t,h,fun k => ?_⟩
  obtain ⟨arm,_,upper,u⟩ := eq k
  have out := (show ∀ l r b z : Bool, (z ^^ (((!l) ^^ l) && (b ^^ z ^^ r ^^ r)))=b
    by decide) l r b z
  rw [out] at u
  have old := upper i (by omega) (by omega)
  rw [show y i=d from if_pos rfl] at old
  refine ⟨arm,u,old,?_,fun j lt => ?_⟩
  · have f := arm.write 0
    rw [Wake.start,← Carrier.add] at f
    exact f.trans (by unfold pulse at u;unfold raw at old;rw [old,u])
  rw [upper _ (by omega) (by omega)]
  simp [y,show i+1+j≠i by omega,show i+1+j-(i+1)=j by omega]

end Rule30.Transit.Wake
