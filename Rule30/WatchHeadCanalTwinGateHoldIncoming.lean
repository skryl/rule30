import Rule30.WatchHeadCanalTwinGateHoldLoop

/-! The last westward crossing naturally supplies the request.
The clocked comparison schedule does nothing until the request. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
open Packet Plan.Packed
open Rail (Carry)
set_option Elab.async false

variable {x : Row} {t : Nat}

theorem ready (a : Carry x 41) : Loaded (run x 116) := by
  obtain ⟨q,v,l,r⟩ := a.frame (t:=116) (by decide)
  have u : 9≤(Rail.stage 116).width ∧ ∀v∈(Rail.stage 116).free,
      agree 9 ((Rail.stage 116).val v) 0x16e=true := by decide +kernel
  exact ⟨q.phase (by decide),r.replace u.1 (u.2 _ l)⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem invisible : ∀i : Fin 116,let d := Rail.stage i.val
    11≤d.width ∧ ∀z∈d.free,
    ((1+i.val)%13=0 → (d.val z).testBit 5=false) ∧
    ((1+i.val)%13=6 → (d.val z).testBit 9=false ∧ (d.val z).testBit 10=false) :=
  by decide +kernel

theorem arrival (a : Carry x 41) (l : t<116) :
    Idle (run x t) (1+t) ∧ Waiting (run x t) (1+t) := by
  obtain ⟨q,v,h,r⟩ := a.frame (t:=t) (by omega)
  obtain ⟨z,m⟩ := invisible ⟨_,l⟩
  have u : 11≤(Rail.stage t).width := z
  obtain ⟨g,xr⟩ := m _ h
  exact ⟨⟨fun i => (r 5 (by omega)).symm.trans (g i),
    fun i => ⟨(r 9 (by omega)).symm.trans (xr i).1,(r 10 (by omega)).symm.trans (xr i).2⟩⟩,
    q.phase (by omega),(a.pulse.transfer.1.1 _ (by omega)).2⟩

theorem ahead (a : Lower x 41 (10+t)) : Idle x t ∧ Waiting x t := by
  refine ⟨⟨?_,?_⟩,a.west.phase (by omega),a.behind⟩
  · intro e;exact ((a.phase (u:=10) (by omega)) 35).trans (by decide +kernel)
  intro e
  have d := a.phase (u:=16) (by omega)
  exact ⟨(d 31).trans (by decide +kernel),(d 30).trans (by decide +kernel)⟩

theorem incoming (f : Schedule) (m k : Nat) (u : m+116=13*k)
    (a : Carry (run x m) 41) (q : ∀i<m,Lower (run x i) 41 (10+i)) :
    (∀i≤13*k,path x f i=run x i) ∧ Pending (path x f) k := by
  have r (i : Nat) (l : i<13*k) : Idle (run x i) i ∧ Waiting (run x i) i := by
    by_cases g : i<m
    · exact ahead (q _ g)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
    obtain ⟨⟨e,s⟩,y,w⟩ := arrival a (t:=d) (by omega)
    rw [run_add]
    exact ⟨⟨fun i => e (by omega),fun i => s (by omega)⟩,y.phase (by omega),w⟩
  have e (i : Nat) (l : i≤13*k) : path x f i=run x i :=
    unchanged f (fun j b => (r _ (by omega)).1)
  refine ⟨e,?_,?_⟩
  · rw [e _ (by omega),←u,run_add];exact ready a
  intro i l;rw [e _ (by omega)];exact (r _ l).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
