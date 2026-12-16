import Rule30.BobbinLaceHead

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! Two taps in the unmodified moving Queue. The first operand
sets the phase in which the second one is used. -/
open HiddenTile.Ivy.Fifo (table)
variable (p v : Pairs) (a b : Bool)

theorem writes {u : Pairs} {k : Nat} {x : Bool} (h : front u k x) :
    Twin.feeds (start u) k x (table source k) := by
  obtain ⟨w,h⟩ := h
  obtain ⟨s,g,r,c,d⟩ := Return.writtenBy h
  exact ⟨s,g,w,r,c,h,d⟩

theorem selected (u : Pairs) :
    table source (locate p u+2)=[false] ∧
    table source (locate p u+shift a)=(if a then [false] else Z) := by
  have k := key p
  have l : ∀ j,table source j=birth (phase j) := fun _ => rfl
  rw [l,l]
  have f : phase (locate p u+2)=3 := by
    apply Fin.ext;change (locate p u+2)%5=3
    unfold locate secondEnd;omega
  rw [f]
  refine ⟨rfl,?_⟩
  cases a
  · have h : phase (locate p u+shift false)=4 := by
      apply Fin.ext;change (locate p u+3)%5=4
      unfold locate secondEnd;omega
    rw [h];rfl
  have h : phase (locate p u+shift true)=3 := by
    apply Fin.ext;change (locate p u+7)%5=3
    unfold locate secondEnd;omega
  rw [h];rfl

theorem used :
    let u := tag p v a b
    let t := locate p u
    Twin.feeds (start u) (t+2) a [false] ∧
    Twin.feeds (start u) (t+shift a) b (if a then [false] else Z) := by
  obtain ⟨c,d⟩ := both p v a b
  have g := writes c
  have h := writes d
  rw [(selected p a _).1] at g
  rw [(selected p a _).2] at h
  exact ⟨g,h⟩

theorem predicted (u : Pairs) (h : same u) :
    last u=220*u.length+34+75*(u.map Prod.fst).count true := by
  have d : tally u=15*(u.map Prod.fst).count true := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      obtain ⟨x,y⟩ := x
      rw [same,List.map_cons,List.map_cons,List.cons.injEq] at h
      obtain ⟨e,g⟩ := h
      change x=y at e
      subst y
      rw [increment,ih g,List.map_cons]
      cases x <;> simp [List.count_cons] <;> omega
  rw [last,d,shape];omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
