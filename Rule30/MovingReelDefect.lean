import Rule30.MovingReelBell

/-! A precise comparison at every ordinary tick. Changing the
distant answer can only remove a single high per marked turn.
There are no other differences at the stationary sensor. -/
namespace Rule30.MovingReel
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Fir (view view_run)
open Ruler (frame)

variable {x y z : Row} {i j : Holly.Phase} {t m : Nat} {s r : Register} {f : CyclicScan.Twin.Update}

theorem Prepared.high (g : Prepared x z s f) :
    run x 1589 (-948)=(!(s.advance f).a) := by
  rw [show 1589=1103+486 by decide,g.hears _ (by decide),Nine.beat]
  by_cases a : departure (f s.tally)=0
  · rw [if_pos ⟨a,rfl⟩,show (s.advance f).a=true from (departure.zero _).mp a];rfl
  have b : (s.advance f).a=false := Bool.eq_false_iff.mpr (fun h => a ((departure.zero _).mpr h))
  rw [if_neg (by simp [a]),b]
  decide

theorem afterPulse (g : Nine.Launched x 1113 i z) (h : Nine.Launched y 1113 j z)
    (l : 10526<t) (u : t≤12167) :
    run x t (-85)=run y t (-85) := by
  by_cases q : t≤Nine.date 1113
  · have e := g.lower h q (-85-↑t) (by unfold Nine.rail;omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=Nine.date 1113+(t-Nine.date 1113) by omega,run_add,run_add y]
  apply light_cone
  intro w _ v
  have e := g.lower h (Nat.le_refl _) (w-↑(Nine.date 1113)) (by
    unfold Nine.rail Nine.date at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem Prepared.isolated (g : Prepared x z s f) (h : Prepared y z r f) (l : t<period) :
    run x t (-948)≠run y t (-948) ↔ t=1589 ∧ (s.advance f).a≠(r.advance f).a := by
  by_cases e : t=1589
  · subst t
    simp [g.high,h.high]
  simp only [e,false_and,iff_false]
  intro v
  apply v
  by_cases q : t≤1103
  · exact g.earlyTrace h q
  by_cases p : t-1103≤10526
  · rw [show t=1103+(t-1103) by omega,g.hears _ p,h.hears _ p,Nine.beat,Nine.beat,
      if_neg (by omega),if_neg (by omega)]
  have a := afterPulse g.launch h.launch (t:=t-1103) (by omega) (by unfold period at l;omega)
  rw [view_run,view_run,←run_add,←run_add,view,view,show 1103+(t-1103)=t by omega] at a
  exact a

def notch (m t : Nat) := ∃ k,t=markTime m+period*k+486

theorem Wired.isolated {a b : Bool} (g : Wired x (ringing b) m a s)
    (h : Wired y (ringing b) m a r) (t : Nat) :
    run x t (-948)≠run y t (-948) ↔ notch m t ∧ armed b a s.answer≠armed b a r.answer := by
  by_cases e : t<receiveTime m
  · rw [g.before h (supply.uniform (chime b)) e]
    have q : ¬notch m t := by rintro ⟨k,w⟩;unfold markTime at w;omega
    simp [q]
  let k := (t-receiveTime m)/period
  let u := (t-receiveTime m)%period
  have l : u<period := by unfold u period;omega
  have a' := g.ring.each k
  have b' := h.ring.each k
  have neu : notch m t ↔ u=1589 := by
    constructor
    · rintro ⟨j,q⟩
      unfold u
      unfold markTime period at *
      omega
    intro p
    exact ⟨k,by unfold k markTime period;unfold u period at p;omega⟩
  have eq : t=receiveTime m+(period*k+u) := by unfold u k period;omega
  rw [neu,eq,run_add,run_add y,run_add,run_add (run y _),a'.ready.isolated b'.ready l,
    ←Register.history,←Register.history,chime.active,chime.active]

theorem Wired.onceIsolated {a : Bool} (g : Wired x decoder m a s)
    (h : Wired y decoder m a r) (t : Nat) :
    run x t (-948)≠run y t (-948) ↔ t=markTime m+486 ∧ (a && s.answer)≠(a && r.answer) := by
  by_cases e : t<receiveTime m
  · rw [g.before h decoder.uniform e]
    simp [show t≠markTime m+486 by unfold markTime;omega]
  by_cases l : t<wallTime m
  · have q : t-receiveTime m<period := by unfold wallTime at l;omega
    have z := g.ready.isolated h.ready q
    rw [←run_add,←run_add,show receiveTime m+(t-receiveTime m)=t by omega,
      nandPins.active,nandPins.active] at z
    rw [z,show (t-receiveTime m=1589) ↔ t=markTime m+486 by unfold markTime;omega]
  obtain ⟨j,u⟩ := Nat.exists_eq_add_of_le (show wallTime m≤t by omega)
  have p : t≠markTime m+486 := by unfold wallTime period at l;unfold markTime;omega
  simp only [p,false_and]
  rw [u,run_add,run_add y,endTape.fixed g.finalRow,endTape.fixed h.finalRow]
  simp

theorem Wired.notchValue {a b : Bool} (g : Wired x (ringing b) m a s) (k : Nat) :
    run x (markTime m+period*k+486) (-948)=(!(armed b a s.answer)) := by
  rw [show markTime m+period*k+486=receiveTime m+(period*k+1589) by unfold markTime;omega,
    run_add,run_add (run x _),(g.ring.each k).ready.high,←Register.history,chime.active]

end Rule30.MovingReel
