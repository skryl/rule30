import Rule30.BobbinLogicTailPrimeEpochCycleRun

/-!
Every nonempty finite patch between blank tails supplies every level
on one orbit. A controller for N distinct commands uses at most d+N+1
rays at p=1 when the patch occupies rays zero through d. Raising the
level moves the last controller ray strictly farther west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan
open Ruler (frame)
open Grid.Revisit.Visit.Three (drift)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {d r n p k : Nat}

structure Patch (x : Row) (d : Nat) : Prop where
  east : ∀z : Int, 0<z → x z=false
  edge : x (-↑d)=true
  west : ∀z : Int, z< -↑d → x z=false

theorem Patch.advance (a : Patch x d) (t : Nat) : Patch (frame x t) (d+2*t) := by
  induction t with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Ruler.origin] using a
  | succ t ih =>
    constructor
    · intro z l
      rw [drift,ih.east _ l,ih.east _ (by omega),ih.east _ (by omega)];rfl
    · rw [drift,ih.west _ (by omega),ih.west _ (by omega),
        show -↑(d+2*(t+1):Nat)+2= -↑(d+2*t:Nat) by omega,ih.edge]
      rfl
    · intro z l
      rw [drift,ih.west _ (by omega),ih.west _ (by omega),ih.west _ (by omega)];rfl

theorem Patch.depart (a : Patch x d) (ht : 0<n) :
    ∃r≤d+2*n, Rightmost x (frame x n) (-↑r) := by
  have b := a.advance n
  have z : x (-↑(d+2*n:Nat))≠frame x n (-↑(d+2*n:Nat)) := by
    rw [b.edge,a.west _ (by omega)];decide
  have diff : x≠frame x n := fun h => z (congrFun h _)
  have after : ∀i>0,x i=frame x n i := fun i l => (a.east i l).trans (b.east i l).symm
  obtain ⟨i,h⟩ := exists_rightmost diff after
  have l : i≤0 := by
    by_cases l : 0<i
    · exact False.elim (h.1 (after i l))
    omega
  have lo : -↑(d+2*n:Nat)≤i := by
    by_cases e : i< -↑(d+2*n:Nat)
    · exact False.elim (z (h.2 _ e))
    omega
  exact ⟨(-i).toNat,by omega,by rwa [show -↑(-i).toNat=i by omega]⟩

theorem Patch.level (a : Patch x d) (hp : 0<p) (k : Nat) :
    ∃r≤d+2*(p*2^k), Drive x r p k :=
  a.depart (Nat.mul_pos hp (Nat.pow_pos (by decide)))

theorem Drive.farther (a : Drive x r p k) (b : Drive x n p (k+1)) : r<n := by
  have h := a.period 0
  rw [Ruler.origin,Nat.zero_add] at h
  by_cases l : r<n
  · exact l
  exact False.elim (b.1 (h (-↑n) (by omega)))

/-- Data with a blank tail still gives a finite installation, for every
choice of initial phase. -/
theorem Patch.finite (a : Patch x d) (p i r : Nat) (s : Tape)
    (h : ∀j≥n,s j=false) :
    (∀z : Int, 0<z → install x r p i s z=false) ∧
    (∀z : Int, z< -↑(r+n:Nat) → install x r p i s z=false) := by
  constructor
  · intro z l
    rw [header _ _ _ _ _ z (by omega)]
    exact (a.advance _).east z l
  intro z l
  rw [install,assemble,if_neg (by omega)]
  exact h _ (by omega)

/-- Arbitrarily large alphabets on a single orbit. The actions
are pairwise noncommuting as maps of the suffix. Their order on
the orbit is cyclic and no claim of arbitrary sequencing is made. -/
theorem Patch.alphabet (a : Patch x d) (k : Nat) :
    ∃r≤d+2^(k+1), Drive x r 1 k ∧
      (∀j,tail (frame x ((2^(k+1)+1)*(j+1))) r =
        action x r 1 k j (tail (frame x ((2^(k+1)+1)*j)) r)) ∧
      (∀i j : Fin (2^(k+1)),i≠j → ∃s,
        action x r 1 k i.val (action x r 1 k j.val s) ≠
          action x r 1 k j.val (action x r 1 k i.val s)) := by
  obtain ⟨r,l,h⟩ := a.level (p:=1) (by decide) k
  rw [Nat.one_mul,Nat.mul_comm 2 (2^k),←Nat.pow_succ] at l
  refine ⟨r,l,h,?_,fun i j e => h.noncommuting i.isLt j.isLt (fun q => e (Fin.ext q))⟩
  intro j
  simpa only [duration,Nat.one_mul] using h.autonomous j

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
