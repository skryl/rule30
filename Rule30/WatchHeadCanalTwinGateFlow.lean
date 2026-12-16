import Rule30.WatchHeadCanalTwinGateCheck

/-! Recover the support, first 01, and infinite quiet law from
ordinary Rule 30 rows. No hypothesis is placed above site 26. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Packet
open Meter.Thirteen.Two (Data)
set_option Elab.async false

variable {x : Row} {p : Data} {a : Bool} {t : Nat}

theorem Start.path (h : Start x p) (e : t≤limit p) :
    Lower (run x t) (-41) (5+t) ∧ (atTick p t).holds (run x t) (-41) := by
  induction t with
  | zero =>
    obtain ⟨d,v,r,g⟩ := initial p
    have low : Has x (-40) 41 0x189c989cf08 := by
      have z : ∀i : Fin 41,(0x189c989cf08:Nat).testBit i.val=ground 4 (40-i.val) :=
        by decide +kernel
      intro i l
      rw [show (-40:Int)+↑i=0-↑(40-i:Nat) by omega,h.1]
      exact z ⟨_,l⟩
    refine ⟨h.1.west,v,r,?_⟩
    rw [d,g]
    exact low.append h.2
  | succ t ih =>
    obtain ⟨l,q⟩ := ih (by omega)
    rw [←Nat.add_assoc]
    exact (Stage.advance l q (edges p ⟨_,e⟩)).2

theorem Start.schedule (h : Start x p) (e : t≤limit p) :
    run x t (-3)=tone p t ∧ (t<contact p.1 → ¬hit (run x t) 0) ∧
       (t=contact p.1 → hit (run x t) 0) := by
  obtain ⟨_,v,l,r⟩ := h.path e
  obtain ⟨w,g⟩ := samples p ⟨t,by omega⟩
  obtain ⟨b,c,d⟩ := g v l
  dsimp only at b c d w
  have s : ((atTick p t).val v).testBit 40 = run x t 0 := r 40 (by omega)
  have u : ((atTick p t).val v).testBit 41 = run x t 1 := r 41 w
  refine ⟨(r 37 (by omega)).symm.trans b,?_,?_⟩
  · rintro l ⟨f,i⟩
    rcases c l with z|z
    · exact Bool.false_ne_true (f.symm.trans (s.symm.trans z))
    exact Bool.false_ne_true (z.symm.trans (u.trans i))
  intro z
  exact ⟨s.symm.trans (d z).1,u.symm.trans (d z).2⟩

theorem Start.first (h : Start x (a,true)) : First x 0 (contact a) := by
  have g : contact a≤limit (a,true) := by simp [limit,date]
  exact ⟨(h.schedule g).2.2 rfl,fun i e => (h.schedule (by omega : i≤_)).2.1 e⟩

theorem Start.lock (h : Start x (a,false)) : Locked (run x 41) 0 (4+41) := by
  have lo (n : Nat) (e : n≤41) : Lower (run x n) 0 (4+n) := by
    induction n with
    | zero => exact h.1
    | succ n ih =>
      rw [←Nat.add_assoc]
      exact (ih (by omega)).next
        ((h.schedule (by simpa [limit] using Nat.le_of_succ_le e : n≤_)).2.1
          (by dsimp [contact]; omega))
  obtain ⟨_,v,l,r⟩ := h.path (by simp [limit] : 41≤_)
  obtain ⟨u,f⟩ := quietCheck a
  refine ⟨lo 41 (by decide),_,f v l,?_⟩
  intro i e
  change (_%2^11 : Nat).testBit i=_
  rw [Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,Nat.testBit_shiftRight]
  rw [show (0:Int)+1+↑i= -41+1+↑(41+i:Nat) by omega]
  exact r _ (by omega)

theorem Start.continues (h : Start x (a,false)) (e : 41≤t) :
    Locked (run x t) 0 (4+t) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction j with
  | zero => exact h.lock
  | succ j ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact ih.step.2

theorem Start.silent (h : Start x (a,false)) (t : Nat) :
    run x t (-3)=ground (4+t) 3 ∧ ¬hit (run x t) 0 := by
  by_cases e : 41≤t
  · exact ⟨(h.continues e).1 3,(h.continues e).step.1⟩
  have g := h.schedule (by simp [limit];omega : t≤_)
  refine ⟨?_,g.2.1 (by dsimp [contact];omega)⟩
  rw [g.1,tone,if_neg (by dsimp [date,contact];omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
