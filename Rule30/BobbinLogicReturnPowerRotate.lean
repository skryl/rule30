import Rule30.BobbinLogicReturnPowerRatio

/-! Rotating a repetition unit preserves the number of histories
with a surviving power. When the unit moves the first cursor,
only one of the five branches needs to be counted. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
open Action (act below rep)
open Branch (sec jump)
open Energy (mass sum)
set_option Elab.async false

theorem turnBlock (a b : Tape) (n : Nat) :
    rep (a++b) n++a=a++rep (b++a) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,rep,List.append_assoc,ih]
    simp only [List.append_assoc]

theorem moved (a b : Tape) (n : Nat) : volume n (a++b)≤volume n (b++a) := by
  apply shifted (l:=b)
  intro s l
  have m := congrArg (fun w => mass (below w s)) (turnBlock b a (5^n))
  dsimp only at m
  rw [Action.below.product,Action.below.product,Action.order _ _ n l,
    Energy.mass.join,Energy.mass.join] at m
  rw [Energy.alive,Energy.alive]
  split <;> split <;> omega

theorem cyclic (a b : Tape) (n : Nat) : volume n (a++b)=volume n (b++a) :=
  Nat.le_antisymm (moved a b n) (moved b a n)

theorem forward (u : Tape) (n : Nat) (p : Digit) :
    volume n (sec (rep u 5) p)=volume n (sec (rep u 5) (p+jump u)) := by
  have e : sec (rep u 5) p++sec u p=sec u p++sec (rep u 5) (p+jump u) := by
    have v : (send p (rep u 5)).write=p := (List.cons.inj (Action.rep.first u p [])).1
    have h : rep u 5++u=u++rep u 5 := (Action.rep.back u 5).symm
    have z := congrArg (fun w => sec w p) h
    simp only [sec,send.append,pre,v,Affine.endAt p u] at z
    exact z
  have d : sec (rep u 5) p=sec u p++sec (rep u 4) (p+jump u) := by
    rw [show rep u 5=u++rep u 4 from rfl,sec,send.append,pre,Affine.endAt p u];rfl
  rw [d,List.append_assoc] at e
  rw [d,←List.append_cancel_left e,cyclic]

theorem active {u : Tape} (h : jump u≠0) (n : Nat) :
    volume (n+1) u=5*volume n (sec (rep u 5) 0) := by
  let f i := volume n (sec (rep u 5) i)
  let d := jump u
  have r (i : Digit) : f i=f (i+d) := forward _ _ _
  have same (i : Digit) : f i=f 0 := by
    have cases : i=0 ∨ i=0+d ∨ i=0+d+d ∨ i=0+d+d+d ∨ i=0+d+d+d+d :=
      (show ∀i d : Digit,d≠0 → i=0 ∨ i=0+d ∨ i=0+d+d ∨ i=0+d+d+d ∨ i=0+d+d+d+d
        by decide) i d h
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp only [←r]
  rw [first]
  change sum f=5*f 0
  rw [sum,same 1,same 2,same 3,same 4]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
