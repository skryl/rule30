import Rule30.WatchHeadGaugeInstall

/-! A physical countdown interface. A transfer advertises the normal
rail at its destination throughout all earlier ticks. This includes
the parts of the computation many cards away from that destination. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

open HeadLift (Rail)

structure Due (x : Row) (j : Int) (t : Nat) (q : Bool) (s : Tape) : Prop where
  ready : Live (frame x t) j q s
  earlier : ∀ k<t,∃ p,(p+(t-k))%15=8 ∧ Rail (frame x k) j p ∧ Deck (frame x k) j p s

variable {x : Row} {j : Int} {q : Bool} {s : Tape} {t : Nat}

theorem Due.now (h : Live x j q s) : Due x j 0 q s :=
  ⟨by rw [origin];exact h,fun k e => by omega⟩

theorem Due.advance (h : Due x j t q s) (d : Nat) (l : d≤t) :
    Due (frame x d) j (t-d) q s := by
  constructor
  · rw [←add,Nat.add_sub_of_le l]
    exact h.ready
  intro k b
  obtain ⟨p,u,e,f⟩ := h.earlier (d+k) (by omega)
  rw [←add]
  exact ⟨p,by omega,e,f⟩

theorem Due.pop {c : Card} (h : Due x j t q (put c s)) :
    Due x (j-↑c.width) (t+c.duration q) (c.act q) s := by
  have m := c.strobe q
  constructor
  · rw [add]
    exact h.ready.pop
  intro k b
  by_cases a : k<t
  · obtain ⟨p,u,_,f⟩ := h.earlier k a
    exact ⟨p+c.shift,by omega,presentRail f.top,f.tail⟩
  rw [show k=t+(k-t) by omega,add]
  have r : k-t<c.duration q := by omega
  exact ⟨8+c.shift+(k-t),by omega,h.ready.transfer.1 (k-t) r,
    h.ready.fresh (Nat.le_of_lt r)⟩

theorem Due.job (u : Job) (h : Due x j t q (u.build s)) :
    Due x (j-962) (t+cost (u.act q)) (u.act q) s := by
  rw [Job.build] at h
  have e := h.pop.pop.pop.pop
  have f := compiled u q
  simp only at f
  simp only [Card.width,Card.duration,Card.act,f] at e
  rw [show j-↑(243:Nat)-↑(243:Nat)-↑(243:Nat)-↑(233:Nat)=j-962 by omega,
     show t+170+170+170+(if u.act q then 158 else 173)=t+cost (u.act q) by
       cases u.act q <;> simp [cost] <;> omega] at e
  exact e

theorem Due.run (a : Program) (h : Due x j t q (load a s)) :
    Due x (j-962*↑a.length) (t+elapsed q a) (answer q a) s := by
  induction a generalizing j t q with
  | nil => simpa [answer,elapsed] using h
  | cons u us ih =>
    rw [load] at h
    rw [List.length_cons,answer,elapsed,←Nat.add_assoc,
      show j-962*↑(us.length+1:Nat)=j-962-962*↑us.length by omega]
    exact ih (h.job u)

theorem due (a : Program) (h : Live x j q (load a s)) :
    Due x (j-962*↑a.length) (elapsed q a) (answer q a) s := by
  simpa only [Nat.zero_add] using (Due.now h).run a

end Rule30.HeadGauge
