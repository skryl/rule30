import Rule30.Quad.WaveCycle

/-! Causality tests at the two actual writes. Each compared
trajectory receives a single edit, with no further edits. -/
namespace Rule30.Quad.Wave.Panel
open Ruler Glider

variable {x y : Row} {j : Int} {a : Bool}

theorem switch (h : Armed x j a) : Armed (flip x (j-2)) j (!a) := by
  intro n i hi
  by_cases v : i=1
  · rw [v,flip,Courier.set,if_pos (by omega),show j-2=j-3+↑(1:Nat) by omega,←h n 1 (by omega)]
    cases a <;> decide
  rw [flip,Courier.set,if_neg (by omega),←h n i hi]
  by_cases z : i=0
  · rw [z];cases a <;> decide
  have e : (code a true >>> 2)=(code (!a) true >>> 2) := by cases a <;> decide
  rw [show i=2+(i-2) by omega,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,e]

/-- The opposite write reverses the choice between D and E
at every subsequent call and switches the period of E. -/
theorem redirect (h : Armed x j a) (m : Nat) :
    let y := flip x (j-2)
    let u := frame x (4096*m)
    let v := frame y (4096*m)
    (∀ k,k≠j-2 → y k=x k) ∧
    delta u 2048 (j-4)≠delta v 2048 (j-4) ∧
    delta u 2048 (j-5)≠delta v 2048 (j-5) ∧
    Edge u (address j a) 2048 ∧ Edge v (address j (!a)) 2048 ∧
    Edge u (j-5) (pace a) ∧ Edge v (j-5) (pace (!a)) := by
  have g {z : Row} {b : Bool} (e : Armed z j b) (n : Nat) : Reaction (frame z (4096*n)) j b := by
    induction n with
    | zero => rw [Nat.mul_zero,origin];exact reaction e
    | succ n ih => rw [Nat.mul_succ,add];exact reaction (half ih.armed).1
  have u := g h m
  have v := g (switch h) m
  exact ⟨fun k hk => by rw [flip,Courier.set,if_neg hk],
    by simp [u.choose.1,v.choose.1],by simp [u.choose.2,v.choose.2],
    u.carry,v.carry,u.rate,v.rate⟩

def target (j : Int) (a : Bool) := if a then j-4 else j-5

theorem undo (h : Armed x j a) :
    let k := target j a
    let y := frame x 2048
    let v := flip y k
    v k=x k ∧ (∀ l,l≠k → v l=y l) ∧
      frame v 22 (j-6)=(!frame y 22 (j-6)) := by
  let k := target j a
  let y := frame x 2048
  let v := flip y k
  have e (l : Int) (hl : l≠k) : v l=y l := by
    rw [show v=flip y k from rfl,flip,Courier.set,if_neg hl]
  have f : v k=(!y k) := by simp [v,flip,Courier.set]
  have g : Routed y j a := (store h).1
  have t : Routed v j a := Top.copy g fun l hl => e _ (by unfold k target;split <;> omega)
  have l : (regs v j).select a=(!(regs y j).select a) := by
    unfold k target at f
    cases a <;> simpa [regs,Reg.select] using f
  have c := (reply g).1
  have d := (reply t).1
  rw [delta,l,←c,e _ (by unfold k target;split <;> omega)] at d
  refine ⟨?_,e,?_⟩
  · have b := (reaction h).choose
    have p : delta x 2048 k=true := by
      unfold k target
      cases a
      · exact b.2
      exact b.1
    change v k=x k
    rw [f]
    exact (show ∀ a b : Bool,(a ^^ b)=true → (!b)=a by decide) _ _ p
  exact (show ∀ a b c : Bool,(a ^^ b)=(!(a ^^ c)) → b=(!c) by decide) _ _ _ d

end Rule30.Quad.Wave.Panel
