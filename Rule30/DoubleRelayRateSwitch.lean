import Rule30.DoubleRelayRateLive

/-!
On both sides of a physical reversal the payment starts with the
same two nonzero register amounts, 2q and 3q, for any positive q.
It can increment either register. All later arithmetic, shared tests
and the detector use the new direction.
-/
namespace Rule30.Two.RelayRate
open Recurrent Feedback.Wall
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (payRow)
open RelayAlt (odd)

def mid (q : Nat) := Stage.move (q+1) q
def target (q : Nat) := Stage.move q (q+1)
def direction (u : Bool) (q : Nat) := u ^^ odd (2*q+1)
def add (q : Nat) (b : Bool) : Config PC := ⟨.add b,2*q,3*q⟩

theorem legal (q : Nat) {d : Nat} (h : 2*q+2≤d) : Stage.Legal d (mid q) := by
  rw [mid,Stage.Legal];omega

theorem later (q : Nat) : Later (mid q) := by simp [Later,mid]

theorem next (q : Nat) : (mid q).next=target q := rfl

theorem height (q : Nat) : (mid q).left=(target q).left+1 := by
  exact Stage.lower _ (by rw [mid,Stage.left];omega)

theorem target_left (q : Nat) : (target q).left=base (2*q+1)+q := by
  rw [target,Stage.left,show q+(q+1)=2*q+1 by omega]

theorem picked (u e : Bool) (q : Nat) :
    ((mid q).pick (u ^^ odd (mid q).turns) ^^ e)=((u ^^ e) ^^ odd (target q).turns) := by
  have p := later q
  have v := Stage.final_next (mid q) (u ^^ odd (mid q).turns)
    (by rw [height];omega)
  rw [p.final] at v
  exact p.next.recover _ _ ((p.next.inverted _ e).trans (by rw [v]))

theorem transfer (q : Nat) (u : Bool) :
    let g := u ^^ odd (target q).turns
    let d := direction u q
    (target q).pay g=some (add q d) ∧
    (target q).pay2 g=some (Two.step program (add q d)) ∧
    (target q).pay3 g=(if d then none else some (Two.step program (Two.step program (add q d)))) ∧
    (target q).source g=(if d then Two.step program (Two.step program (add q d))
      else Two.step program (Two.step program (Two.step program (add q d)))) := by
  have k : donor q (u ^^ odd (target q).turns)=direction u q := by
    cases q with
    | zero => cases u <;> rfl
    | succ q =>
      simp [donor,direction,target,Stage.turns,show q+(q+1+1)+1=2*(q+1)+1 by omega]
  dsimp only
  simp only [target,Stage.pay,Stage.pay2,Stage.pay3,Stage.source] at *
  rw [k]
  cases direction u q <;> simp [config,value,Two.step,program,inc,add] <;> omega

def change (z : Row) (q pad : Nat) (e : Bool) :=
  let c := center (mid q).left pad
  if e then toggle (run z 524) (c-168) else run z 524

theorem isolated (z : Row) (q pad : Nat) (i : Int) :
    change z q pad true i≠change z q pad false i ↔ i=center (mid q).left pad-168 :=
  toggle_one _ _ _

variable {x y b q : Nat} {g u : Bool} {z : Row}

theorem Live.choose (o : Live x y g (mid q) u z) (e : Bool)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := change z q (padding x y) e
    let v := u ^^ e
    let d := direction v q
    current a b=some (add q d) ∧
    current (run a 1) b=some (Two.step program (add q d)) ∧
    current (run a 2) b=(if d then none else some (Two.step program (Two.step program (add q d)))) ∧
    (∀ t : Nat, 2<t → t<516 → current (run a t) b=none) ∧
    Live x y g (target q) v (run a 516) ∧
    (∀ t, detector.fires (run a t) ↔
      524+t=Choice.time (mid q).left (padding x y) ∧ v=false) := by
  let n := (target q).left
  let pad := padding x y
  let k := pass x y (mid q)
  have l : (mid q).left=n+1 := height _
  have limit : slots x y-k=(mid q).left := (found o.valid o.later).2.1
  have upper : k≤slots x y := by unfold k pass;omega
  have m : RelayTrack.Matches Stage.mask (up x y) (up y x) g (1040*k+524)
      (change z q pad e) := by
    have r := o.matched.advance 524
    cases e
    · exact r
    apply r.changed
    have b0 := o.limit
    change center (mid q).left pad-168<6*↑(distance (slots x y) pad)+99+↑(1040*k+524:Nat)
    unfold center distance;omega
  obtain ⟨r,v,t⟩ := o.physical
  rw [l] at v t
  have h : change z q pad e=payRow r n pad e := by
    simp only [t,change,l,pad,payRow,Choice.edit,Choice.delay,Choice.site,if_true,Nat.mul_zero,
      Nat.zero_add,Nat.sub_zero,Int.sub_eq_add_neg]
  rw [h] at m
  have j := v.payRead o.credit e
  obtain ⟨f1,f2,f3,_⟩ := transfer q (u ^^ e)
  rw [next,picked,f1,f2,f3] at j
  have live : Live x y g (target q) (u ^^ e) (run (payRow r n pad e) 516) := by
    have w := v.feedback false e
    rw [Bool.xor_false,picked,next] at w
    have m' := m.advance 516
    rw [show 1040*k+524+516=1040*pass x y (target q) by unfold pass;unfold n at l;omega] at m'
    exact ⟨by simp [Later,target],m',_,w,Ferry.resume _ _ _ _⟩
  dsimp only
  change current (change z q pad e) b=_ ∧ _
  rw [h]
  refine ⟨?_,?_,?_,?_,live,?_⟩
  · rw [observed m (by decide) (by omega) (by omega),limit,l];exact j.1
  · have b1 := m.advance 1
    rw [Nat.add_assoc] at b1
    rw [observed b1 (by decide) (by omega) (by omega),limit,l];exact j.2.1
  · have b2 := m.advance 2
    rw [Nat.add_assoc] at b2
    rw [observed b2 (by decide) (by omega) (by omega),limit,l];exact j.2.2
  · intro i lo hi
    have w := m.advance i
    rw [Nat.add_assoc] at w
    rw [observed w (by omega) (by omega) (by omega),limit,l]
    simp [inspect,show 524+i≠524 by omega,show 524+i≠525 by omega,show 524+i≠526 by omega,
      show 524+i≠8 by omega,show 524+i≠7 by omega,show 524+i≠6 by omega,
      show 524+i≠5 by omega,show 524+i≠4 by omega]
  intro i
  rw [l,Choice.later]
  by_cases e0 : i<516
  · apply iff_of_false _ (by omega)
    have big : 1040≤center (n+1) pad := by
      have p := v.tape.space.room
      rw [RelayTrack.size] at p
      unfold center distance pad;omega
    intro hit
    apply v.tape.early (t:=524+i) (by omega)
    rw [run_add]
    intro a
    have bound : detector.start+a.val≤72 := by
      have := a.isLt
      change a.val<(List.ofFn (fun j : Fin 137 => pattern.testBit j.val)).length at this
      rw [List.length_ofFn] at this
      change -64+(a.val:Int)≤72;omega
    refine Eq.trans ?_ (hit a)
    apply light_cone
    intro idx _ hi
    cases e
    · rfl
    exact Eq.symm (Decidable.byContradiction (fun e => by
      have := (Ferry.isolated r n pad idx).mp e;omega))
  rw [show i=516+(i-516) by omega,run_add,live.alarm]
  unfold n
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.RelayRate
