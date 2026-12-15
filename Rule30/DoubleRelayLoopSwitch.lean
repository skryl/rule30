import Rule30.DoubleRelayLoopLive

/-!
On both normalization sweeps of an odd amount 2q+1 the pay
instruction reaches equal register values q,q. Complementing the
selector changes the increment direction without changing either
present amount. The live invariant holds again one instruction later.
-/
namespace Rule30.Two.Loop
open Recurrent Feedback.Wall
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (Matches Valid payRow)

def mid : Nat → Bool → Stage
  | 0,false => .back 0 1
  | 0,true => .cross 0 0
  | q+1,false => .cross (q+2) q
  | q+1,true => .home (q+2) q

def target (q : Nat) (late : Bool) :=
  if late then Stage.home q q else Stage.cross q q

def label (late g : Bool) := if late then PC.keep g else PC.give g

theorem legal (q : Nat) (late : Bool) {d : Nat} (h : 2*q+2≤d) :
    Stage.Legal d (mid q late) := by
  cases q <;> cases late <;> rw [mid,Stage.Legal] <;> omega

theorem later (q : Nat) (late : Bool) : Later (mid q late) := by
  cases q <;> cases late <;> simp [Later,mid]

theorem next (q : Nat) (late : Bool) : (mid q late).next=target q late := by
  cases q <;> cases late <;> rfl

theorem height (q : Nat) (late : Bool) : (mid q late).left=(target q late).left+1 := by
  rw [← next,Stage.lower _ (by
    simp only [Nat.pos_iff_ne_zero,ne_eq,Stage.active]
    cases q <;> cases late <;> simp [mid])]

theorem transfer (q : Nat) (late g : Bool) :
    (target q late).pay g=some ⟨label late g,q,q⟩ ∧
    (target q late).extra g=none ∧
    Two.step program ⟨label late g,q,q⟩=(target q late).source g := by
  cases late <;> cases g <;> exact ⟨rfl,rfl,rfl⟩

def change (z : Row) (q : Nat) (late : Bool) (pad : Nat) (f : Bool) :=
  let c := center (mid q late).left pad
  if f then toggle (run z 524) (c-168) else run z 524

theorem isolated (z : Row) (q : Nat) (late : Bool) (pad : Nat) (i : Int) :
    change z q late pad true i≠change z q late pad false i ↔
      i=center (mid q late).left pad-168 := toggle_one _ _ _

variable {x y b q : Nat} {g u late : Bool} {z : Row}

theorem Live.choose (o : Live x y g (mid q late) u z) (f : Bool)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let v := u ^^ f
    let w := change z q late (padding x y) f
    current w b=some ⟨label late v,q,q⟩ ∧
    (∀ t : Nat, 0<t → t<516 → current (run w t) b=none) ∧
    Live x y g (target q late) v (run w 516) ∧
    View (Two.step program ⟨label late v,q,q⟩) (run w 516) ∧
    (∀ t, detector.fires (run w t) ↔
      524+t=Choice.time (mid q late).left (padding x y) ∧ v=false) := by
  let a := mid q late
  let n := (target q late).left
  let pad := padding x y
  let k := pass x y a
  have e : a.left=n+1 := height _ _
  have p : a.pick u=u := by
    unfold a;cases q <;> cases late <;> rfl
  have l : a.next=target q late := next _ _
  have limit : slots x y-k=a.left := (found o.valid o.later).2.1
  have upper : k≤slots x y := by unfold k pass;omega
  have m : Matches (up x y) (up y x) g (1040*k+524) (change z q late pad f) := by
    have h := o.matched.advance 524
    cases f
    · exact h
    have b0 : (mid q late).left≤slots x y := o.limit
    apply h.changed
    change center (mid q late).left pad-168<
      6*↑(distance (slots x y) pad)+99+↑(1040*k+524:Nat)
    unfold center distance;omega
  obtain ⟨r,v,t⟩ := o.physical
  change Ready r a.left _ a _ _ at v
  change z=board r a.left pad at t
  rw [e] at v t
  have h : change z q late pad f=payRow r n pad f := by
    change (if f then toggle (run z 524) (center a.left pad-168) else run z 524)=_
    simp only [t,e,payRow,Choice.edit,Choice.delay,Choice.site,if_true,Nat.mul_zero,Nat.zero_add,
      Nat.sub_zero,Int.sub_eq_add_neg]
  rw [h] at m
  have j := v.payRead o.credit f
  rw [l,p,(transfer q late _).1,(transfer q late _).2.1] at j
  have live : Live x y g (target q late) (u ^^ f) (run (payRow r n pad f) 516) := by
    have w := v.feedback false f
    rw [Bool.xor_false,p,l] at w
    have m' := m.advance 516
    rw [show 1040*k+524+516=1040*pass x y (target q late) by unfold pass;unfold n at e;omega] at m'
    exact ⟨by unfold target Later;split <;> simp,m',_,w,Ferry.resume _ _ _ _⟩
  dsimp only
  change current (change z q late pad f) b=_ ∧ _
  rw [h]
  refine ⟨?_,?_,live,?_,?_⟩
  · rw [observed m (by decide) (by omega) (by omega),limit,e]
    exact j.1
  · intro i lo hi
    have w := m.advance i
    rw [Nat.add_assoc] at w
    rw [observed w (by omega) (by omega) (by omega),limit,e]
    by_cases z1 : i=1
    · subst i;exact j.2
    simp [inspect,show 524+i≠524 by omega,show 524+i≠525 by omega,show 524+i≠8 by omega,
      show 524+i≠5 by omega,show 524+i≠4 by omega]
  · rw [(transfer _ _ _).2.2];exact live.view
  intro i
  have m0 : (mid q late).left=n+1 := e
  have h0 := v.tape.payAlarm f i
  rw [Stage.picked,p,Stage.raw_next v.valid (by omega),l,
    (show Later (target q late) by unfold Later target;split <;> simp).raw,Ferry.Job.accepts] at h0
  rw [m0];exact h0

end Rule30.Two.Loop
