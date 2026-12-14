import Rule30.Crossing.Restore

/-!
An explicit rule for the fixed left program of an indefinitely
repeated protected instruction. Finite approximations agree wherever
both are defined. Periodicity follows from the physical return.
-/
namespace Rule30.PhaseReader.Memory.Route.Tape
open Packet Plan.Packed Routing Strip

private theorem longer (o : Op) (y : Row) {m n : Nat} (le : n ≤ m) :
    Op.Pins (o.fill y m) (o.width+n) (o.fill y n) := by
  intro i lo hi
  induction m with
  | zero =>
    have z : n=0 := by omega
    subst n;rfl
  | succ m prev =>
    by_cases eq : m+1=n
    · rw [eq]
    rw [Op.fill]
    dsimp only
    rw [if_neg (by omega)]
    exact prev (by omega)

private theorem congruent (o : Op) {y z : Row} {n : Nat} (h : Op.Pins y n z) :
    o.fill y n = o.fill z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i lo hi => h _ (by omega) hi)
    funext i
    rw [Op.fill,Op.fill]
    simp only [e,h _ (show -(↑(n+1):Int) ≤ -(n:Int)-1 by omega) (by omega)]

def paper (o : Op) : Nat → Row
  | 0 => fun _ => false
  | n+1 => o.fill (paper o n) (o.width*n)

private theorem nested (o : Op) {m n : Nat} (le : n ≤ m) :
    Op.Pins (paper o m) (o.width*n) (paper o n) := by
  induction n generalizing m with
  | zero => intro i lo hi;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [paper,paper,Nat.mul_succ,Nat.add_comm,
        ← congruent o (ih (m:=m) (by omega))]
      exact longer _ _ (Nat.mul_le_mul_left _ (by omega))

def field (o : Op) : Row := fun i => paper o (-i).toNat i

private theorem page (o : Op) (n : Nat) : Op.Pins (field o) (o.width*n) (paper o n) := by
  intro i lo hi
  by_cases h : n ≤ (-i).toNat
  · exact nested o h _ lo hi
  exact (nested o (n:=(-i).toNat) (m:=n) (by omega) i
    (by
      by_cases h0 : o.width=0
      · rw [h0,Nat.zero_mul] at lo;omega
      have p := Nat.mul_le_mul_right (-i).toNat (show 1 ≤ o.width by omega)
      omega) hi).symm

variable {o : Op} {x : Row}

theorem supplied (safe : Protected o) (pos : 0 < o.width) (h : Same x (field o) 0) :
    o.Present x ∧ Same (o.turn x) (field o) 0 := by
  have use (n : Nat) :
      Op.Pins x (o.width+o.width*n) (o.fill (paper o n) (o.width*n)) := by
    intro i lo hi
    rw [h i hi]
    exact page o (n+1) _ (by rw [Nat.mul_succ];omega) hi
  refine ⟨(advance safe (use 0)).1,?_⟩
  intro i hi
  have p := Nat.mul_le_mul_right (-i).toNat (show 1 ≤ o.width by omega)
  exact ((advance safe (use (-i).toNat)).2 i (by omega) hi).trans
    (page o (-i).toNat _ (by omega) hi).symm

theorem returns (safe : Protected o) (pos : 0 < o.width) :
    Tail.Return (field o) 0 o.ticks o.width := by
  intro i hi
  have p := (supplied safe pos (x:=field o) (fun _ _ => rfl)).2 i hi
  rw [Connect.turn_eq,atSite,show -(o.width:Int)+i=i-o.width by omega] at p
  simpa [front,run] using p

theorem finite (safe : Protected o) (pos : 0 < o.width) :
    ∃ start period : Nat, o.width ≤ start ∧ 0 < period ∧
      start + period ≤ o.width+2^(Tail.size 0 o.ticks o.width) ∧
      ∀ i : Int, i ≤ -(start:Int) → field o (i-period) = field o i := by
  obtain ⟨a,b,lt,le,eq⟩ := Tail.periodic (returns safe pos) pos
  refine ⟨o.width+a,b-a,by omega,by omega,by omega,fun i lo => ?_⟩
  have p := eq (-(o.width:Int)-a-i).toNat
  rw [show -(o.width:Int)-a-↑(-(o.width:Int)-a-i).toNat=i by omega,
    show -(o.width:Int)-b-↑(-(o.width:Int)-a-i).toNat=i-↑(b-a) by omega] at p
  exact p.symm

end Rule30.PhaseReader.Memory.Route.Tape
