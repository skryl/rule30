import Rule30.WatchHeadCanalMeterThirteenLinkSend

/-! The first sampled high at +2 precedes the first +1 by
five ticks, independent of the number of transfer stations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Packet
open Cycle (date)

variable {x : Row} {j t n : Nat}

theorem rest (h : Lower x 41 (10+date j)) : x 2=false := by
  have g : Lower x 41 5 := h.phase (by unfold date;omega)
  exact (g 39).trans (by decide +kernel)

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

theorem transfer (h : Pulse x 41) (l : t<124) (u : t%13=7) :
    run x t 2=false := by
  have c : ∀i : Fin 124,i.val%13=7 →
      ((start::crossing)[i.val]?).any (fun e => decide (2≤e.fixed) && e.bits%2^2==0)=true :=
    by decide +kernel
  exact (Prime.sample (m:=2) (w:=0) h (by omega) (c ⟨t,l⟩ u) 1 (by decide)).symm

theorem pulse (h : Pulse x 41) : Contact (run x 124) true := by
  have c := Prime.sample (m:=9) (w:=0x13e) (i:=124) h (by decide) (by decide +kernel)
  exact ⟨(h.transfer.1.1 124 (by decide)).1.phase (by decide),c⟩

theorem firstUp (q : Lower x 41 10) {k : Nat} (g : First x 41 k)
    (p : Pulse (run x k) 41) (e : date j=k+124) :
    FirstUp (run x) j ∧ ∀i<date j,¬hit (run x i) 0 := by
  have low (i : Nat) (l : i≤k) : Lower (run x i) 41 (10+i) := by
    induction i with
    | zero => exact q
    | succ i ih => exact (ih (by omega)).next (g.2 _ l)
  have sane (i : Nat) (l : i≤date j) : Lower (run x i) 0 (11+i) ∧ ¬hit (run x i) 0 := by
    by_cases a : i≤k
    · exact ⟨(low _ a).west.phase (by omega),(low _ a).behind⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (show ¬i<k by omega))
    rw [run_add]
    obtain ⟨b,d⟩ := p.transfer.1.1 u (by omega)
    exact ⟨b.phase (by unfold date at e;omega),d⟩
  refine ⟨⟨fun _ l => (sane _ l).1,?_,by rw [e,run_add];exact pulse p⟩,
    fun i l => (sane i (by omega)).2⟩
  intro r l
  by_cases a : date r≤k
  · exact rest (low _ a)
  obtain ⟨u,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (show ¬date r<k by omega))
  rw [f,run_add]
  exact transfer p (by unfold date at *;omega) (by unfold date at *;omega)

theorem routed (h : Start x (bearing n) (true,true)) :
    FirstUp (run x) (lap n) ∧ ∀i<date (lap n),¬hit (run x i) 0 :=
  firstUp h.line (route h).1 (route h).2 (by unfold date lap entry distance;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
