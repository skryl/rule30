import Rule30.BobbinLogicReturnNormal
import Rule30.BobbinLogicEnergyDensity

/-! The power support of U at depth n counts entering histories
where some positive power of U has a productive descendant.
It suffices to inspect exactly 5^n copies on each history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
open Action (act below rep)
open Energy (mass alive sum)
open Branch (sec)
set_option Elab.async false

def volume (n : Nat) (u : Tape) := Energy.count n alive (rep u (5^n))

theorem family {s : Tape} {n : Nat} (l : s.length=n) (u : Tape) (m : Nat) :
    mass (below (rep u (5^n*m)) s)=m*mass (below (rep u (5^n)) s) := by
  rw [Action.rep.mul]
  have h := (Scale.copies ⟨Action.order u s n l,rfl⟩ m).2
  rw [h,Energy.mass.repEq]

theorem any {s : Tape} {n : Nat} (l : s.length=n) (u : Tape) :
    (∃m,0<mass (below (rep u m) s)) ↔ 0<mass (below (rep u (5^n)) s) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨m,p⟩
  apply Nat.pos_of_ne_zero
  intro h
  have e := family l u m
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le
    (Nat.le_mul_of_pos_left m (Nat.pow_pos (by decide : 0<5)) : m≤5^n*m)
  rw [h,Nat.mul_zero,t,Action.rep.add,Action.below.product,Energy.mass.join] at e
  omega

theorem onPaths {a b : Tape} {n : Nat}
    (e : ∀s : Tape,s.length=n → alive (below b s)≤alive (below a s)) :
    Energy.count n alive b≤Energy.count n alive a := by
  induction n generalizing a b with
  | zero => exact e [] rfl
  | succ n ih =>
    apply Energy.sum.mono
    intro i
    apply ih
    exact fun s l => e (i::s) (by rw [List.length_cons,l])

theorem stable (n : Nat) (u : Tape) {m : Nat} (p : 0<m) :
    volume n (rep u m)=volume n u := by
  have t (s : Tape) (l : s.length=n) :
      alive (below (rep (rep u m) (5^n)) s)=alive (below (rep u (5^n)) s) := by
    rw [←Action.rep.mul,Nat.mul_comm m,alive,alive,family l]
    simp only [Nat.mul_eq_zero,Nat.ne_of_gt p,false_or]
  exact Nat.le_antisymm (onPaths (fun s h => Nat.le_of_eq (t s h)))
    (onPaths (fun s h => Nat.le_of_eq (t s h).symm))

theorem delayed (n : Nat) (u : Tape) : volume (n+1) u≤5*volume n u := by
  rw [←stable n u (by decide : 0<5),volume,volume,Nat.pow_succ',Action.rep.mul]
  exact Energy.alive.later _ n 1

theorem first (n : Nat) (u : Tape) :
    volume (n+1) u=sum (fun i => volume n (sec (rep u 5) i)) := by
  have q : Branch.Quiet (rep u 5) := by
    intro i
    exact (List.cons.inj (Action.rep.first u i [])).1
  rw [volume,Nat.pow_succ',Action.rep.mul,Energy.count]
  simp only [Branch.sec.rep q,volume]

theorem still (n : Nat) {u : Tape} (q : Branch.Quiet u) :
    volume (n+1) u=sum (fun i => volume n (sec u i)) := by
  rw [first]
  simp only [Branch.sec.rep q,stable _ _ (by decide : 0<5)]

theorem zero (u : Tape) : volume 0 u=alive u := by
  simp only [volume,Nat.pow_zero,Energy.count,rep,List.append_nil]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
