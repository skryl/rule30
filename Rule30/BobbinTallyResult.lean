import Rule30.BobbinTallyPhysical

/-! An arbitrary fan-in count, followed by a second count of actual
generated signals and an independent carry. Both are observed
arbitrarily far beyond the alarm budget on the original five. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false
set_option maxRecDepth 12000


open Rotor.Front.Pair.Compass

theorem triangular (n : Nat) : 2*span n=n*(n+1)+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold span at ih ⊢
    rw [list,List.length_append,List.length_replicate,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

theorem half (a b c : Bool) :
    answer 2 (total [a,b]) c=[c,a ^^ b,a && b,a && b] := by decide +revert

theorem full (a b c : Bool) :
    total (answer 2 (total [a,b]) c)=(a ^^ b ^^ c).toNat+
      2*((a && b) || (a && c) || (b && c)).toNat := by decide +revert

variable (f : Word → Bool) (x : Word) (c : Bool) (a : Word)

theorem contrast (e : f x=false) (d : Bool) (b : Word) (g : b.length=a.length)
    (h : total a+c.toNat≠total b+d.toNat) {r : Nat} (l : span a.length≤r) :
    let n := a.length
    let k := total a+c.toNat
    let j := date f x n (3*r+2)+readout r n k
    Weft.Distinct (device f n).task x (c::a) (d::b) j := by
  have u : total a+c.toNat≤r := by
    have s := long a.length
    have t := bound a
    unfold span at l
    cases c <;> simp <;> omega
  have q := (physical f x c a e l).2.2 _ u
  have v := (physical f x d b e (r:=r) (by rw [g];exact l)).2.2 _ u
  rw [g] at v
  refine Weft.separate _ _ _ _ e (by rw [List.length_cons,List.length_cons,g])
    q.2.2.1 v.2.2.1 ?_
  rw [decide_eq_true rfl,decide_eq_false (Ne.symm h)]
  decide

theorem physicalAlarm :
    let p := (device f a.length).task
    let y := c::a
    let z := Weft.row p x y
    let q := CTS.initial source (seed f x c a)
    Weft.simulation.Rel q z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted q) ∧
    (Watched.alarm.eventually z ↔ f x=true) ∧
    (f x=true → Weft.seen p x y (Weft.launch p x y+Weft.size p) X ∧
      Weft.seen p x y (Weft.limit p x y) [] ∧
      Weft.time p x y (Weft.limit p x y)<Weft.due p x y ∧
      Watched.Control.First z (Weft.due p x y)) := by
  let p := (device f a.length).task
  let y := c::a
  exact ⟨Weft.begins p x y,Weft.sound p x y,Weft.detector p x y,
    fun e => ⟨(Weft.echo p x y e).2.2.1,(Weft.final p x y e).2⟩⟩

theorem beyond (e : f x=false) (h : Nat) :
    let n := a.length
    let d := device f n
    let y := c::a
    let k := h+Weft.Deadline.budget (Weft.encoding d.task x.length) (x++y)
    let atTime := date f x n
    ∃r, let j := atTime (3*r)
        k<Weft.time d.task x y j ∧ k<(line source (seed f x c a) j).length ∧
        reads d x y j (operands r n) a ∧
        reads d x y (atTime (3*r+1)) (pins r n) (answer n (total a) c) ∧
        observed d x y (atTime (3*r+2)) r n (total a+c.toNat) ∧
        possible (seed f x c a) j r n c a ∧
        ∀t,¬Watched.alarm.fires (run (Weft.row d.task x y) t) := by
  let p := (device f a.length).task
  let k := h+Weft.Deadline.budget (Weft.encoding p x.length) (x++c::a)
  let r := k+span a.length+1
  have g : span a.length≤r := by unfold r;omega
  have u : k<3*r := by unfold r;omega
  obtain ⟨j,l,_⟩ := late f x c a e (3*r)
  obtain ⟨s,t,w⟩ := physical f x c a e g
  exact ⟨r,Nat.lt_trans u j,Nat.lt_trans u l,s,t,w,changeable f x c a e g,Weft.quiet p _ _ e⟩


end Rule30.ForwardLoom.Bobbin.Trit.Tally
