import Rule30.DoubleRelayBobbinTrackPulsePortCone

/-! A certificate checks each intervening opportunity, including the
final marker. All off-phase start dates are excluded analytically. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse Packet
set_option Elab.async false

variable {x : Row} {b c : Bool} {v n m : Nat}

theorem gate.marks (h : gate x b) (t : Nat) :
    mark (run x t) ↔ t%8=5 ∧ offered (run x t) := by
  by_cases l : t<5
  · exact iff_of_false (h.quiet t l) fun p => by have := p.1; omega
  have z := every h.reset (t-5)
  rw [←run_add,show 5+(t-5)=t by omega,show ((t-5)%8=0) ↔ t%8=5 by omega] at z
  exact z

/-- The initial row is at a data date. The next data date is d ticks
later. Exactly one marker starts before it, three ticks earlier. -/
structure Arrival (x : Row) (d : Nat) (c : Bool) : Prop where
  positive : 3≤d
  early : ∀i,i+3<d → ¬mark (run x i)
  seen : mark (run x (d-3))
  signal : gate (run x d) c

theorem Arrival.first {d : Nat} (u : Arrival x d c) (i : Nat) (e : i+3≤d) :
    mark (run x i) ↔ i+3=d := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_cases l : i+3<d
    · exact False.elim (u.early i l h)
    · omega
  · rw [show i=d-3 by omega]
    exact u.seen

theorem Arrival.echo {d : Nat} (u : Arrival x d c) :
    run x d 4=c ∧ run x (d+2) 2=(!c) ∧ Ready (run x (d+5)) := by
  rw [run_add x d 2,run_add x d 5]
  exact ⟨u.signal.2.2.2.2,u.signal.echo,u.signal.reset⟩

def check (v m : Nat) (c : Bool) : Bool :=
  (List.range m).all (fun i =>
    let p := digit (roll 3 v (8*i+5))
    p != 3 && p != 19) &&
  (digit (roll 3 v (8*m+5)) == (if c then 19 else 3))

theorem verified (h : gate x b) (w : Has x 1 n v) (l : 8*m+10≤n)
    (u : check v m c=true) : Arrival x (8*m+8) c := by
  rw [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at u
  have y : packet (run x (8*m+5))=(if c then 19 else 3) := (short w h m l).trans u.2
  have a : mark (run x (8*m+5)) := by
    rw [h.marks,offered,y]
    cases c <;> simp
  refine ⟨by omega,?_,a,?_⟩
  · intro i e g
    obtain ⟨s,d⟩ := (h.marks i).mp g
    have z := u.1 (i/8) (List.mem_range.mpr (by omega))
    rw [offered,show i=8*(i/8)+5 by omega,short w h (i/8) (by omega)] at d
    simp at z
    exact d.elim z.1 z.2
  · have r := h.reset.laps m
    rw [←run_add,show 5+8*m=8*m+5 by omega] at r
    have v := load r ((h.marks _).mp a).2
    rw [←run_add,y,show event (if c then 19 else 3)=c by cases c <;> rfl] at v
    exact v

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
