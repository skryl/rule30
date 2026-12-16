import Rule30.WatchHeadCanalMeterThirteenSplitLineTable

/-! The three checked paths send the same 16-cell packet.
The second and third have identical dates at every station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
open Packet
open Link (bearing distance)
variable {x : Row} {n : Nat} {a u : Bool}

set_option maxRecDepth 9000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem checked (v : permitted a u) :
    check 16 (gate a u) (steps a u)=true ∧ (steps a u).length=138+13*u.toNat := by
  cases a <;> cases u <;> first | decide +kernel | simp [permitted] at v

theorem Start.ready (h : Start x n (a,true)) (v : permitted a u) :
    (gate a u).holds (path x n (u,true) 4) (bearing n-41) := by
  have e : ∀i : Fin 41,(0x1a6117ce74a:Nat).testBit i.val=ground 15 (40-i.val) :=
    by decide +kernel
  have l : Has (path x n (u,true) 4) (bearing n-41+1) 41 0x1a6117ce74a := by
    intro i hi
    rw [show bearing n-41+1+↑i=bearing n-↑(40-i:Nat) by omega,
      h.initial _ (t:=4) (by decide)]
    exact e ⟨i,hi⟩
  have r := h.written v
  rw [show bearing n+1=bearing n-41+1+↑(41:Nat) by omega] at r
  cases a <;> cases u
  · exact ⟨6,by decide,l.append r⟩
  · exact ⟨6,by decide,l.append r⟩
  · simp [permitted] at v
  exact ⟨6,by decide,l.append r⟩

theorem Start.send (h : Start x n (a,true)) (v : permitted a u) :
    let y := path x n (u,true) 4
    trace y (bearing n-41) 16 (138+13*u.toNat) ∧
      Pulse (run y (138+13*u.toNat)) (bearing n-41) := by
  have low : Lower (path x n (u,true) 4) (bearing n-41) 16 :=
    (h.initial _ (t:=4) (by decide)).west
  have r := verified low (h.ready v) (checked v).1
  rw [(checked v).2] at r
  exact ⟨r.1,r.1.2.phase (by cases u <;> decide),r.2⟩

theorem Start.arrive (h : Start x n (a,true)) (v : permitted a u) (j : Nat) :
    let y := path x n (u,true)
    let d := bearing n-41-41*↑j
    let k := launch u+129*j
    FirstAt (fun i => hit (y i) d) k ∧ Pulse (y k) d := by
  have r := deliver (h.send v).1 (h.send v).2 j
  have atime : launch u+129*j=4+(138+13*u.toNat+129*j) := by unfold launch;omega
  dsimp only
  rw [atime,tail _ _ _ (by decide)]
  refine ⟨⟨?_,?_⟩,r.2⟩
  · change hit (path x n (u,true) (4+(138+13*u.toNat+129*j))) _
    rw [tail _ _ _ (by decide)]
    exact r.1.1
  intro i l
  change ¬hit (path x n (u,true) i) _
  by_cases b : i<4
  · rw [show bearing n-41-41*↑j=bearing n-41*↑(j+1:Nat) by omega]
    exact (h.initial _ (by omega)).far j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [tail _ _ _ (by decide)]
  exact r.1.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
