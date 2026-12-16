import Rule30.WatchHeadCanalWelcomeWatch

/-! After an earlier disturbance, the station is physically back
on phase for the final three required ticks. The accepted low is
the first low at this clock phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library

def sample (x : Row) (t : Nat) := phase 73 t ∧ line x t=false

variable {x : Row} {t : Nat}

theorem Arrival.restore (h : Arrival x t) :
    intact x 73 (t+65) ∧ ∀r,65≤r → r<73 → line x (t+r)=field (t+r) 73 := by
  have p : Steer.Present (run (run x t) 65) 76 false := h.packet.next
  constructor
  · intro i l
    rw [run_add,h.near,p.below _ (by omega)]
    unfold Steer.wall Steer.base
    congr 2
    omega
  intro r a b
  rw [h.trace _ b,Trace.noise,decide_eq_false (by omega),Bool.xor_false]

theorem Arrival.accept (h : Arrival x t) : Admit x 73 (t+73) := by
  have f (r : Nat) (a : t+65≤r) (b : r<t+73) : agrees x 73 r := by
    intro _
    rw [show r=t+(r-t) by omega]
    exact h.restore.2 _ (by omega) (by omega)
  constructor
  · exact keeps h.restore.1 _ (by omega) (fun _ a b => f _ a (by omega))
  · omega
  · exact fun r a b => f _ (by omega) b
  · have e := h.phase
    unfold edge at e
    unfold Welcome.phase
    omega
  have p : Steer.Present (run (run x t) 65) 76 false := h.packet.next
  have g := (strip p).flag 0 (by decide)
  rw [←run_add,←run_add,Int.natCast_zero,Int.add_zero] at g
  exact g.symm

theorem Arrival.firstSample (h : Arrival x t) :
    sample x (t+73) ∧ ∀r<t+73,¬sample x r := by
  refine ⟨⟨h.accept.due,h.accept.low⟩,?_⟩
  intro r l u
  have a := h.phase
  have b := u.1
  have f : r<t := by
    unfold edge at a
    unfold Welcome.phase at b
    have e₁ : (↑t:Int)%137=86 := by
      have g : (↑t:Int)=86+137*(-2*↑t-11*((95-25*↑t)/137)+7) := by omega
      omega
    have e₂ : (↑r:Int)%137=22 := by
      have g : (↑r:Int)=22+137*(-2*↑r-11*((73-25*↑r)/137)) := by omega
      omega
    omega
  have w : field r 73=true := by
    rw [coincides b]
    decide
  have v := u.2
  rw [h.clear _ f,w] at v
  cases v

theorem Arrival.lost (h : Arrival x t) :
    line x (t+44)=false ∧ field (t+44) 73=true ∧
    line x (t+46)=false ∧ field (t+46) 73=true ∧
    line x (t+60)=false ∧ field (t+60) 73=true ∧
    ¬sample x (t+60) := by
  have d := h.firstSample.2 (t+60) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,d⟩ <;> try rw [h.trace _ (by omega)]
  all_goals rw [h.near];decide

theorem Arrival.regenerate (h : Arrival x t) (n : Nat) :
    Hit (run x (t+73+65*n)) (73-19*↑n) := by
  rw [run_add]
  exact h.accept.hit.repeat n

theorem never (h : quiet x) (t : Nat) : ¬sample x t := by
  intro p
  have f := p.2
  rw [h,coincides p.1] at f
  exact (by decide : Steer.wall (73+66) 73≠false) f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
