import Rule30.WatchHeadCanalMeterThirteenAlarm

/-! Each of two ports admits a single active bit. The singleton port
is high-active at site 1 and the pair port low-active at site −2. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

def Beating (y : Nat → Row) (t : Nat) :=
  y t (-11)=beat 11 t ∧ y t (-26)=beat 26 t

def Finish (y : Nat → Row) (j : Nat) :=
  Pair (y (13*j+7)) false ∧ Single (y (13*j+13)) false ∧
    tape (y (13*j+20))=[] ∧ Notified y j

variable {y : Nat → Row} {j r n : Nat}

private theorem strike (q : ∀i<13*j+7,y i (-↑r)=beat r i)
    (p : ∀i,y (13*j+7+i)=run (y (13*j+7)) i)
    (a : (∀i<n,run (y (13*j+7)) i (-↑r)=beat r (7+i)) ∧
      run (y (13*j+7)) n (-↑r)=false) (h : beat r (7+n)=true) :
    Struck y r (13*j+(7+n)) := by
  refine ⟨?_,by rw [←Nat.add_assoc,p];exact a.2,by rw [period];exact h⟩
  intro i l
  by_cases g : i<13*j+7
  · exact q _ g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  rw [p,Nat.add_assoc,period]
  exact a.1 k (by omega)

theorem pairRelease (q : ∀i<13*j+7,Beating y i) (a : Stored (y (13*j+7)) false)
    (p : ∀i,y (13*j+7+i)=run (y (13*j+7)) i) : Finish y j := by
  refine ⟨paired a,?_,?_,notify
    (strike (r:=11) (n:=13) (fun i l => (q i l).1) p (occupancy a) (by decide))
    (strike (r:=26) (n:=54) (fun i l => (q i l).2) p (monitor a) (by decide))⟩
  · rw [show 13*j+13=13*j+7+6 by omega,p]
    exact reread a
  rw [show 13*j+20=13*j+7+13 by omega,p]
  exact emptied a

theorem release (q : ∀i<13*j,Beating y i) (a : Fire (y (13*j)))
    (p : ∀i,y (13*j+i)=run (y (13*j)) i) : Drain y j ∧ Notified y j := by
  have h : Stored (y (13*j+7)) false := by rw [p];exact a.write
  have b (i : Nat) (l : i<13*j+7) : Beating y i := by
    by_cases e : i<13*j
    · exact q _ e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [Beating,p,period,period]
    exact a.intact (by omega)
  obtain ⟨u,v,w,z⟩ := pairRelease b h (fun i => by rw [Nat.add_assoc,p,p,run_add])
  exact ⟨⟨singleton a.1,a.2,u,v,w⟩,z⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
