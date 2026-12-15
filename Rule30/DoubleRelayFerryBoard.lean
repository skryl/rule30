import Rule30.DoubleRelayFerryGate

/-!
The second slot controls the increment instruction. Its selector and
one command bit specify the receiver. Changing the selector alone
reverses the next direction and leaves a legal tape and packet.
-/
namespace Rule30.Two.Ferry
open Recurrent Recurrent.Line Feedback.Wall
open Choice (board center distance time returned)

variable {r : Row} {j : Job} {n d : Nat} {g : Bool}

theorem Ready.early (a : Ready r n j g d) {t : Nat} (l : t≤1040*n) :
    ¬detector.fires (run (board r n d) t) := by
  have e := Feedback.Pad.silent (r:=r) (qs:=words n j) a.legal.base a.space
    (t:=t) (by rw [size];omega)
  rwa [size,show Feedback.Pad.width (2*n) d=distance n d by
    unfold Feedback.Pad.width distance;omega] at e

theorem Ready.alarm (a : Ready r n j g d) (t : Nat) :
    detector.fires (run (board r n d) t) ↔ t=time n d ∧ j.accepts g := by
  induction n generalizing r j g t with
  | zero =>
    have p : Choice.Ready r 0 0 0 g d := ⟨rfl,a.legal,a.space,a.phase⟩
    rw [p.endClock,j.empty g a.exactSize.symm]
  | succ n ih =>
    by_cases h : t<1040
    · exact iff_of_false (a.early (by omega)) (by rw [Choice.later];omega)
    rw [show t=1040+(t-1040) by omega,run_add,Choice.turn,ih a.next,
      j.acceptable _ (by rw [← a.exactSize];omega),Choice.later]
    exact and_congr (by omega) Iff.rfl

def payRow (r : Row) (n d : Nat) (f : Bool) :=
  if f then Choice.edit (board r (n+1) d) (n+1) d 0 true else run (board r (n+1) d) 524

def receiver (z : Row) (c : Int) := z (c-168) ^^ !z (c-252)

theorem isolated (r : Row) (n d : Nat) (i : Int) :
    payRow r n d true i≠payRow r n d false i ↔ i=center (n+1) d-168 := by
  simpa only [payRow,if_pos,if_neg,Bool.false_eq_true,Choice.delay,Nat.mul_zero,Nat.zero_add,
    Nat.sub_zero,Choice.site,Int.sub_eq_add_neg] using
    Choice.isolated (board r (n+1) d) (n+1) d 0 true i

private theorem report (r : Row) (n d : Nat) (i : Int) :
    payRow r n d false (center (n+1) d-240+i)=run (Choice.stage r false) 4 i := by
  rw [Choice.stage_false]
  unfold frame
  rw [payRow,if_neg (by decide)]
  rw [translate,← run_add,show center (n+1) d-240+i=center (n+1) d+(i-240) by omega,
    Choice.positioned]
  rfl

theorem Ready.chosen (a : Ready r (n+1) j g d) (f : Bool) :
    let z := payRow r n d f
    let c := center (n+1) d
    z (c-168)=(choose j.a g ^^ f) ∧ z (c-252)=j.b.2 ∧ receiver z c=(j.pick g ^^ f) := by
  have h := report r n d 72
  have u := report r n d (-12)
  obtain ⟨p,q⟩ := a.response false
  rw [q,Bool.xor_false,show center (n+1) d-240+72=center (n+1) d-168 by omega] at h
  rw [p,show center (n+1) d-240+(-12)=center (n+1) d-252 by omega] at u
  have b : payRow r n d f (center (n+1) d-168)=(choose j.a g ^^ f) ∧
      payRow r n d f (center (n+1) d-252)=j.b.2 := by
    cases f
    · exact ⟨by rw [Bool.xor_false,h],u⟩
    have m := (isolated r n d (center (n+1) d-168)).mpr rfl
    have s : payRow r n d true (center (n+1) d-252)=j.b.2 := by
      rw [← u];exact Decidable.byContradiction (fun e => by have := (isolated r n d _).mp e;omega)
    rw [h] at m
    exact ⟨by cases w : choose j.a g <;> simp [w] at m ⊢ <;> exact m,s⟩
  dsimp only
  refine ⟨b.1,b.2,?_⟩
  rw [receiver,b.1,b.2,← j.select g f]
  have e (x : Bool) : (x ^^ !j.b.2)=choose j.b x := by
    cases j with
    | pair => cases x <;> rfl
    | send k l => cases k <;> cases x <;> rfl
  exact e _

theorem resume (r : Row) (n d : Nat) (f : Bool) :
    run (payRow r n d f) 516=board (returned r false f) n d := by
  cases f
  · rw [payRow,if_neg (by decide)]
    rw [← run_add,show 524+516=1040 by decide,Choice.turn,Choice.returned_false]
  exact Choice.resumed r n d true

theorem Ready.afterPay (a : Ready r (n+1) j g d) (f : Bool) :
    Ready (returned r false f) n j.next (receiver (payRow r n d f) (center (n+1) d)) d := by
  rw [(a.chosen f).2.2]
  simpa only [Bool.xor_false] using a.feedback false f

theorem Ready.safePay (a : Ready r (n+1) j g d) (f : Bool) (t : Nat) (p : t<516) :
    ¬detector.fires (run (payRow r n d f) t) := by
  have c : 1040≤center (n+1) d := by
    have l := a.space.room
    rw [size] at l
    unfold center distance
    omega
  intro h
  apply a.early (t:=524+t) (by omega)
  rw [run_add]
  intro i
  have b : detector.start+i.val≤72 := by
    have := i.isLt
    change i.val<(List.ofFn (fun j : Fin 137 => pattern.testBit j.val)).length at this
    rw [List.length_ofFn] at this
    change -64+(i.val:Int)≤72;omega
  refine Eq.trans ?_ (h i)
  apply light_cone
  intro j _ hj
  cases f
  · rfl
  exact Eq.symm (Decidable.byContradiction (fun e => by
    have := (isolated r n d j).mp e;omega))

theorem Ready.payAlarm (a : Ready r (n+1) j g d) (f : Bool) (t : Nat) :
    detector.fires (run (payRow r n d f) t) ↔
      524+t=time (n+1) d ∧ j.next.accepts (j.pick g ^^ f) := by
  by_cases p : t<516
  · exact iff_of_false (a.safePay f _ p) (by rw [Choice.later];omega)
  rw [show t=516+(t-516) by omega,run_add,resume,(a.afterPay f).alarm,(a.chosen f).2.2,
    Choice.later]
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.Ferry
