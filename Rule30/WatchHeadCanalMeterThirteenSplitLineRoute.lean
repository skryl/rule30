import Rule30.WatchHeadCanalMeterThirteenSplitLineSend

/-! A single low on the generated slot at the sender changes
the date of the first sampled high at the distant receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
open Two (Data)
open Link (bearing distance)
open Cycle (date)

variable {x : Row} {p : Data} {a u : Bool} {n t : Nat}

theorem lower41 (h : Lower x (bearing n) (11+t)) : Lower x 41 (10+t) := by
  have r := Fork.westward h (distance n+1)
  rw [show bearing n-41*↑(distance n+1:Nat)=41 by unfold bearing distance;omega] at r
  exact r.phase (by unfold distance;omega)

theorem Start.incoming (h : Start x n (a,true)) (v : permitted a u) :
    FirstAt (fun i => hit (path x n (u,true) i) 41) (entry n u) ∧
      Pulse (path x n (u,true) (entry n u)) 41 := by
  have s := h.arrive v (distance n)
  dsimp only at s
  rwa [show bearing n-41-41*↑(distance n)=41 by unfold bearing distance;omega] at s

theorem Start.approach (h : Start x n (a,true)) (v : permitted a u) (l : t≤entry n u) :
    Lower (path x n (u,true) t) 41 (10+t) := by
  induction t with
  | zero => exact lower41 (h.initial _ (by decide))
  | succ i ih =>
    by_cases b : i<4
    · exact lower41 (h.initial _ (by omega))
    rw [tail _ _ _ (by omega)]
    exact (ih (by omega)).next ((h.incoming v).1.2 _ l)

theorem Start.up (h : Start x n (a,true)) (v : permitted a u) :
    let y := path x n (u,true)
    Link.FirstUp y (lap n u) ∧ ∀i<date (lap n u),¬hit (y i) 0 := by
  let k := entry n u
  let j := lap n u
  let y := path x n (u,true)
  have e : date j=k+124 := by
    unfold j lap Link.lap date k entry launch distance;omega
  have f (i : Nat) : y (k+i)=run (y k) i := tail _ _ _ (by unfold k entry launch;omega) _
  have p : Pulse (y k) 41 := (h.incoming v).2
  have sane (i : Nat) (l : i≤date j) : Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0 := by
    by_cases b : i≤k
    · have g := h.approach v b
      exact ⟨g.west.phase (by omega),g.behind⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (show ¬i<k by omega))
    rw [f]
    obtain ⟨c,d⟩ := p.transfer.1.1 r (by omega)
    exact ⟨c.phase (by unfold date at e;omega),d⟩
  change Link.FirstUp y j ∧ ∀i<date j,¬hit (y i) 0
  refine ⟨⟨fun _ l => (sane _ l).1,?_,by rw [e,f];exact Link.pulse p⟩,
    fun i l => (sane i (by omega)).2⟩
  intro r l
  by_cases b : date r≤k
  · exact Link.rest (h.approach v b)
  obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (show ¬date r<k by omega))
  rw [g,f]
  exact Link.transfer p (by unfold date at *;omega) (by unfold date at *;omega)

theorem Start.report (h : Start x n (a,true)) (v : permitted a u) :
    Link.Report (path x n (u,true)) (lap n u) := by
  obtain ⟨g,f⟩ := h.up v
  exact Link.action (fun i l => ⟨g.1 i (by omega),f i l⟩) g.2.1 g.2.2
    (tail _ _ _ (by unfold date;omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
