import Rule30.WatchHeadCanalMeterThirteenTwoSwitch

/-! Replacing either slot pair is allowed in the diagnostic.
The final pair alone controls the mark, the drain and the two clocks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two

variable {x : Row} {p : Data} {t : Nat}

theorem future (x : Row) (q r : Data) (l : 2≤t) (i : Nat) :
    path x q r (t+i)=run (path x q r t) i := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [show t=k+2 by omega,show k+2+i=k+i+2 by omega,path,path,run_add]

theorem Start.flow (a : Start x p) (q r : Data) (u : 2≤t) (l : t≤stop r) :
    At (path x q r t) t r := by
  induction t with
  | zero => omega
  | succ i ih =>
    by_cases g : i=1
    · subst i; exact a.rewrite q r
    have h := ih (by omega) (by omega)
    rw [future _ _ _ (by omega)]
    exact (h.advance l).2

theorem Start.mark (a : Start x p) (q r : Data) :
    Two.mark (path x q r 8)=positive r :=
  (a.flow q r (by decide) (length r)).mark

theorem Start.before (a : Start x p) (q r : Data) (l : t<stop r) :
    Lower (path x q r t) 0 (11+t) ∧ ¬hit (path x q r t) 0 := by
  match t with
  | 0 => exact ⟨a.1,(a.begin.advance (by have := length p;omega)).1⟩
  | 1 => exact ⟨(a.first q).1,((a.first q).advance (by have := length q;omega)).1⟩
  | t+2 =>
    have g := a.flow q r (t:=t+2) (by omega) (by omega)
    exact ⟨g.1,(g.advance l).1⟩

theorem Start.dark (a : Start x p) (q r : Data) (h : positive r=false) (t : Nat) :
    ¬hit (path x q r t) 0 := by
  by_cases u : t<stop r
  · exact (a.before q r u).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have g := a.flow q r (t:=stop r) (by have := length r;omega) (by omega)
  rw [future _ _ _ (by have := length r;omega)]
  exact (g.lock h).forever 0 k

theorem Start.quiet (a : Start x p) (q r : Data) (h : positive r=false) (t : Nat) :
    Lower (path x q r t) 0 (11+t) := by
  induction t with
  | zero => exact a.1
  | succ t ih =>
    by_cases e : t<2
    · exact (a.before q r (by have := length r;omega)).1
    rw [future _ _ _ (by omega)]
    exact ih.next (a.dark q r h _)

theorem Start.silent (a : Start x p) (q r : Data) (h : positive r=false) (i : Nat) :
    ¬alarm (path x q r) i ∧ ¬Meter.alarm (path x q r) i :=
  ⟨dormant (fun t _ => a.quiet q r h t 11),Thirteen.quiet (fun t _ => a.quiet q r h t 26)⟩

theorem Start.lit (a : Start x p) (q : Data) :
    FirstAt (fun t => hit (path x q (true,true) t) 0) 13 ∧
    Drain (path x q (true,true)) 1 ∧ Notified (path x q (true,true)) 1 := by
  have f := (a.flow q (true,true) (t:=13) (by decide) (by decide)).release
  have g (t : Nat) (l : t<13) := a.before q (true,true) (t:=t) l
  exact ⟨⟨f.now,fun i l => (g i l).2⟩,
    release (j:=1) (fun i l => ⟨(g i l).1 11,(g i l).1 26⟩) f
      (fun k => future _ _ _ (by decide) k)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
