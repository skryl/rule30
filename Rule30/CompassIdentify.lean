import Rule30.CompassShort

/-!
A prefix of the tape before an answer already contains the
following instructions. Their two literal control bits can be
recovered by evolving a common right word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Motion (Tape)
open Ruler
open FastReturn (Agree)

def before (w : Tape) := arm (contact false w)

variable {o d : Command} {p q : Program} {u v : Tape} {k n i : Nat}

private theorem state (o : Command) (u : Tape) :
    Active o (contact false u) (start (o.load u) 0) := start_ready _ _

theorem before_eq : Agree (before u) (before v) (k+1977) ↔ Agree u v k := by
  refine ⟨?_,fun h => arm_same (reset_same h)⟩
  intro h
  have x := state sample u
  have y := state sample v
  let a := start (sample.load u) 0
  let b := start (sample.load v) 0
  have same (j : Int) (lo : -1681-k≤j) : run a 953 j=run b 953 j := by
    by_cases e : j<296
    · have f := x.left (295-j).toNat
      have g := y.left (295-j).toNat
      rw [show (295:Int)-↑(295-j).toNat=j by omega] at f g
      exact f.trans ((h _ (by omega)).trans g.symm)
    have f := x.tag (start_pack _ _) (1681+j).toNat
    have g := y.tag (start_pack _ _) (1681+j).toNat
    rw [show (-1681:Int)+↑(1681+j).toNat=j by omega] at f g
    exact f.trans g.symm
  intro j hj
  have e := Ruler.same (a:= -1681-k) same 1681 (-1-j-1681) (by omega)
  rw [frame,frame,←run_add,←run_add,show (-1:Int)-j-1681+↑(1681:Nat)= -1-j by omega] at e
  exact (x.reset.2 j).symm.trans (e.trans (y.reset.2 j))

theorem command_eq (h : Agree (o.load u) (d.load v) k) (le : 657≤k) : o=d := by
  have a : (!o.replace)=(!d.replace) := h 655 (by omega)
  have b : (!o.datum)=(!d.datum) := h 656 (by omega)
  have ea : o.replace=d.replace := by simpa using congrArg Bool.not a
  have eb : o.datum=d.datum := by simpa using congrArg Bool.not b
  change Command.mk o.replace o.datum=Command.mk d.replace d.datum
  rw [ea,eb]

theorem load_eq : Agree (o.load u) (d.load v) (k+2634) ↔ o=d ∧ Agree u v k := by
  constructor
  · intro h
    refine ⟨command_eq h (by omega),?_⟩
    have same (j : Int) (lo : -2634-k≤j) :
        start (o.load u) 0 j=start (d.load v) 0 j := by
      rw [start,start]
      split
      · exact h _ (by omega)
      rfl
    intro j hj
    have e := Ruler.same (a:= -2634-k) same 2634 (-1-j-2634) (by omega)
    rw [frame,frame,show (-1:Int)-j-2634+↑(2634:Nat)= -1-j by omega] at e
    exact ((state o u).reset.2 j).symm.trans (e.trans ((state d v).reset.2 j))
  rintro ⟨rfl,h⟩
  exact load_same o h

def depth : Nat → Nat
  | 0 => 0
  | n+1 => 657+2634*n

theorem more (k : Nat) : depth (k+2)=depth (k+1)+2634 := by
  rw [depth,depth,Nat.mul_succ,Nat.add_assoc]

theorem header_eq : Agree (o.load u) (d.load v) (depth 1) ↔ o=d := by
  refine ⟨fun h => command_eq h (by decide),?_⟩
  rintro rfl
  exact fun j hj => load_same o (u:=u) (v:=v) (k:=0) (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    _ (by change j<657 at hj;omega)

def Matches (p : Program) (i : Nat) (q : Program) (j k : Nat) :=
  ∀ r<k, p (i+r)=q (j+r)

theorem matches_succ (p q : Program) (i j k : Nat) :
    Matches p i q j (k+1) ↔ p i=q j ∧ Matches p (i+1) q (j+1) k := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun r hr => ?_⟩
    simpa only [show i+1+r=i+(r+1) by omega,show j+1+r=j+(r+1) by omega]
      using h (r+1) (by omega)
  rintro ⟨a,b⟩ r hr
  match r with
  | 0 => exact a
  | r+1 =>
    rw [show i+(r+1)=i+1+r by omega,show j+(r+1)=j+1+r by omega]
    exact b r (by omega)

theorem finish_first (n : Nat) : finish n 0=false := by
  have e := offsets n
  rw [finish]
  rw [if_neg (by omega),input,seed,if_neg (by omega)]
  simp

theorem match_finite (p q : Program) (m n i j k : Nat) :
    Agree (build p (finish m) i n) (build q Schedule.bare j k) (depth k) ↔
      k≤n ∧ Matches p i q j k := by
  induction k generalizing i j n with
  | zero =>
    exact ⟨fun _ => ⟨Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,
      fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    rw [build,matches_succ]
    match n with
    | 0 =>
      constructor
      · intro h
        have e : finish m 0=true := h 0 (by rw [depth];omega)
        rw [finish_first] at e
        contradiction
      rintro ⟨le,_⟩
      omega
    | n+1 =>
      rw [build]
      match k with
      | 0 =>
        rw [header_eq]
        exact ⟨fun h => ⟨by omega,h,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,fun h => h.2.1⟩
      | k+1 =>
        rw [more,load_eq,ih,Nat.succ_le_succ_iff]
        exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩

theorem match_forever (p q : Program) (i j k : Nat) :
    Agree (tape p i) (build q Schedule.bare j k) (depth k) ↔ Matches p i q j k := by
  induction k generalizing i j with
  | zero =>
    exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    rw [fixed,build,matches_succ]
    match k with
    | 0 =>
      rw [header_eq]
      exact ⟨fun h => ⟨h,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,fun h => h.1⟩
    | k+1 => rw [more,load_eq,ih]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
