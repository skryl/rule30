import Rule30.BobbinLogicReturnSubstRampStep

/-! The two substitutions record the order of the directives. Even the
two counts of the resulting word suffice to separate every pair of finite
histories. The schedule below is finite and supplied at initialization. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Step
open Drift (Sends)
open Data (tag payload)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def seed : Word := [false,false,true]
def tally (w xs : Word) := xs.foldl (fun v b => update b v) w
def record (xs : Word) := tally seed xs.reverse

theorem next (b : Bool) (xs : Word) :
    record (b::xs) = update b (record xs) := by
  rw [record,tally,List.reverse_cons,List.foldl_append]
  rfl

theorem counts (b : Bool) (w : Word) :
    (update b w).count false=(if b then 1 else 2)*w.count false+w.count true ∧
    (update b w).count true=w.count false := by
  induction w with
  | nil => simp [update]
  | cons d w ih =>
    rw [update,List.flatMap_cons,List.count_append,List.count_append,←update,ih.1,ih.2]
    cases d <;> cases b <;> simp [letter,List.count_cons] <;> omega

theorem bounds (xs : Word) :
    (record xs).count false>(record xs).count true ∧ 0<(record xs).count true := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [next,(counts b _).1,(counts b _).2]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem split {b c : Bool} {xs ys : Word}
    (h : (record (b::xs)).count false=(record (c::ys)).count false)
    (g : (record (b::xs)).count true=(record (c::ys)).count true) :
    b=c ∧ (record xs).count false=(record ys).count false ∧
      (record xs).count true=(record ys).count true := by
  rw [next,next,(counts ..).1,(counts c _).1] at h
  rw [next,next,(counts ..).2,(counts c _).2] at g
  have x := bounds xs
  have y := bounds ys
  cases b <;> cases c <;> simp at * <;> omega

theorem longer (b : Bool) (xs : Word) : 1 < (record (b::xs)).count true := by
  rw [next,(counts ..).2]
  have h := bounds xs
  omega

theorem unique {xs ys : Word}
    (h : (record xs).count false=(record ys).count false)
    (g : (record xs).count true=(record ys).count true) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons c ys =>
      change 1=_ at g
      exact False.elim ((Nat.ne_of_lt (longer c ys)) g)
  | cons b xs ih =>
    cases ys with
    | nil =>
      change _=1 at g
      exact False.elim ((Nat.ne_of_lt (longer b xs)) g.symm)
    | cons c ys =>
      obtain ⟨rfl,u,v⟩ := split h g
      exact congrArg (List.cons b) (ih u v)

theorem distinguish {xs ys : Word}
    (h : (tally seed xs).count false=(tally seed ys).count false)
    (g : (tally seed xs).count true=(tally seed ys).count true) : xs=ys := by
  apply List.reverse_inj.mp
  apply unique <;> simp only [record,List.reverse_reverse] <;> assumption

def path (b : Bool) := lane b ++ finish b
def invoke (b : Bool) (z : Tape) := Drift.command 0 (path b) z
def script : Word → Tape → Tape
  | [],z => z
  | b::xs,z => invoke b (script xs z)

theorem issue (b : Bool) (z : Tape) (w : Word) :
    turns ⟨0,invoke b z ++ payload w⟩ 52=⟨0,z ++ payload (update b w)⟩ := by
  have x : Sends (path b) (payload w) (path b) (payload (update b w)) :=
    (all b w).thenRun (compose b w)
  have c := Drift.written 0 (path b) z
  rw [invoke,show 52=(path b).length by cases b <;> rfl,c.run x.1,x.2,
    show Fifo.Scale.exit 0 (path b)=0 by cases b <;> rfl]

theorem several (xs : Word) (z : Tape) (w : Word) :
    turns ⟨0,script xs z ++ payload w⟩ (52*xs.length)=⟨0,z ++ payload (tally w xs)⟩ := by
  induction xs generalizing w with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,script,issue,ih]
    rfl

theorem extended (b : Bool) (xs : Word) (z : Tape) (w : Word) :
    turns (scan 0 (program (fun _ => script xs z) w b)) (52*(b::xs).length)=
      ⟨0,z ++ payload (tally w (b::xs))⟩ := by
  rw [List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,run,several]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Step
