import Rule30.WatchHeadScaleReturn

/-!
The recurring decision agrees with equality of the latest changed
values at this invocation. Between invocations A, B, U and V all
increase while the receiver retains the original difference.
-/
namespace Rule30.HeadScale.Input
open HeadRates (State Bits tick)
open HeadSplit (odd)
open HeadCompare (writeX)
open HeadCascade (Written)

variable (c : Input)

theorem count (m : Nat) :
    let a := c.state.visit (8*m)
    let b := c.state.visit (8*m+1)
    (∀ i, a.a i=c.state.a i+c.state.bits.rate i*(2*m)) ∧
    b.a 2=a.a 2+1 ∧ b.a 3=a.a 3 ∧ b.bits.pick=c.near ∧
    decide (b.a 2=b.a 3)=c.equal := by
  have f (i : HeadRates.Lane) :
      (c.state.visit (8*m)).a i=c.state.a i+c.state.bits.rate i*(2*m) := by
    rw [show 8*m=4*(2*m) by omega,c.state.growth]
  have e : (c.state.visit (8*m)).hand=false := by
    rw [show 8*m=2*(4*m) by omega,c.state.hand_at];rfl
  have g := (c.state.visit (8*m)).choice.1
  rw [e,if_neg (by decide)] at g
  have q : (c.state.visit (8*m+1)).a 2=c.u+1+4*m := by
    rw [State.visit,g.1,f 2,show c.state.a 2=c.u from rfl,
      show c.state.bits.rate 2=2 from rfl];omega
  have r : (c.state.visit (8*m+1)).a 3=c.v+4*m := by
    rw [State.visit,g.2,f 3,show c.state.a 3=c.v from rfl,
      show c.state.bits.rate 3=2 from rfl];omega
  have h : (c.state.visit (8*m+1)).hand=true := by
    rw [State.visit,State.next,e];rfl
  dsimp only
  refine ⟨f,g.1,g.2,?_,by simp [q,r,equal]⟩
  have z (n : Nat) : odd (n+4*m)=odd n := by simp [odd,show (n+4*m)%2=n%2 by omega]
  simp [State.bits,Bits.pick,h,q,r,z,near]
  cases odd (c.u+1) <;> cases odd c.v <;> rfl

theorem full (n r : Nat) (h : radius c.state c.p (8*c.growth n)≤r) :
    let t := c.offset n
    let a := decode (run c.seed t) r
    let b := decode (run c.seed (t+736)) (r+736)
    let d := decode (run c.seed (t+1472)) (r+1472)
    let z := run (c.scene n) 1473
    (∀ i, a.a i=c.state.a i+c.state.bits.rate i*(2*c.growth n)) ∧
    b.a 2=a.a 2+1 ∧ b.a 3=a.a 3 ∧
    (if b.bits.pick then d.a 0=b.a 0+1 ∧ d.a 1=b.a 1
     else d.a 0=b.a 0 ∧ d.a 1=b.a 1+1) ∧
    z c.source=b.bits.pick ∧ ∃ j, Report z j (decide (b.a 2=b.a 3)) := by
  let m := 8*c.growth n
  have g : Panel (run c.seed (c.offset n)) c.state c.p m := c.running _
  have y : Panel (run c.seed (c.offset n+736)) c.state c.p (m+1) := by
    rw [run_add];exact g.next
  have w : Panel (run c.seed (c.offset n+1472)) c.state c.p (m+1+1) := by
    rw [show c.offset n+1472=c.offset n+736+736 by omega,run_add];exact y.next
  change radius c.state c.p m≤r at h
  have h₁ : radius c.state c.p (m+1)≤r+736 := by unfold radius seat tick at *;omega
  have h₂ : radius c.state c.p (m+1+1)≤r+1472 := by unfold radius seat tick at *;omega
  dsimp only
  rw [g.parsed _ h,y.parsed _ h₁,w.parsed _ h₂]
  obtain ⟨a,b,d,p,q⟩ := c.count (c.growth n)
  unfold m
  refine ⟨a,b,d,?_,?_,?_⟩
  · generalize 8*c.growth n = j
    exact (c.state.visit (j+1)).choice.2
  · exact (c.replay n).source.trans p.symm
  rw [q,c.gap]
  exact (c.replay n).report

theorem repeated_write (n : Nat) (h : c.low≤c.high) :
    let t := c.offset n
    let s := c.state.visit (8*c.growth n+1)
    let a := decide (s.a 2=s.a 3)
    run c.seed (t+1473+c.gate) t=(!a) ∧
    Written (run c.seed (t+1473+(c.gate+10))) (-7+↑t) (writeX c.k a) a := by
  obtain ⟨_,x,y⟩ := (c.replay n).writer h
  rw [←c.gap,←run_add,c.physical,Int.zero_add,←Nat.add_assoc] at x
  rw [←c.gap,←run_add] at y
  dsimp only
  rw [(c.count _).2.2.2.2]
  refine ⟨x,⟨?_,?_⟩⟩
  · obtain ⟨a,b,d⟩ := y.fields
    rw [c.physical,←Nat.add_assoc] at a b d
    exact ⟨by rw [show -7+↑(c.offset n)+1=(-7+1)+↑(c.offset n) by omega];exact a,
      by rw [show -7+↑(c.offset n)+2=(-7+2)+↑(c.offset n) by omega];exact b,d⟩
  have g := y.guard
  rw [c.physical,←Nat.add_assoc] at g
  rw [show -7+↑(c.offset n)+3=(-7+3)+↑(c.offset n) by omega]
  exact g

end Rule30.HeadScale.Input
