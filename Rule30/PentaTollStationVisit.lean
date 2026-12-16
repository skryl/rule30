import Rule30.PentaTollStationFeed

/-! Strong induction over actual every-turn reads, starting
from the same unmodified low command on every turn. -/
namespace Rule30.Penta.Toll.Station.Driven
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} {u : Driver Q} {m : Film}

structure Pass (u : Driver Q) (m : Film) (k : Nat) : Prop where
  base : prior m k (-1)=false
  pin : m (period*k) (-1)=(u.roster k).mode.pin (u.vals u.stream k)
  tap : m (period*k+8) (-1)=answer u.roster (u.vals u.stream) k
  departure : Boarding (drift (m (period*k)) 10270 (-4740)) (supply (prog u.roster) (k+1))
    (data u.roster (u.vals u.stream) (k+1))
  next : Ready (prior m (k+1)) (prog u.roster) (k+1) (data u.roster (u.vals u.stream) (k+1))

theorem visits (g : Driven u m) (k : Nat) : Pass u m k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have a : Ready (prior m k) (prog u.roster) k (data u.roster (u.vals u.stream) k) := by
      cases k with
      | zero => rw [prior,if_pos rfl,g.row];exact u.loaded
      | succ k => exact (ih k (by omega)).next
    have r := u.accepts k
    rw [←u.returnAt m k (fun i h => (ih i h).tap)] at r
    have c : (u.roster k).dest (u.vals u.stream k)=
        data u.roster (u.vals u.stream) (k+1) := u.next _ _
    obtain ⟨b,e,t,d,q⟩ := Card.pass (y:=supply (prog u.roster) (k+1)) r a.installed
    have f : m (period*k)=raise (prior m k)
        (u.shared.voltage m (period*k) || initialMask u.D u.preload (period*k)) :=
      g.atTurn k
    rw [←f,c] at d q
    rw [←f] at e t
    rw [←g.advance] at q
    rw [←g.within _ _ (by unfold period;decide)] at t
    exact ⟨b,e,t,d,q⟩

theorem screen (g : Driven u m) :
    Screen m (fun k => data u.roster (u.vals u.stream) (k+1)) := by
  constructor
  · intro k
    rw [depart,g.within _ _ (by unfold period;decide)]
    exact ⟨_,(g.visits k).departure⟩
  intro k j a
  rw [depart,Nat.add_assoc,g.within _ _ (by unfold period;omega),
    g.within _ _ (by unfold period;omega),run_add]

theorem changed (g : Driven u m) (t : Nat) (i : Int) :
    m (t+1) i≠step (m t) i ↔ i= -1 ∧ u.extra m (t+1)=true := by
  constructor
  · rw [g.update]
    by_cases e : i= -1
    · cases u.extra m (t+1) <;> simp [e]
    simp [e]
  rintro ⟨rfl,h⟩
  obtain ⟨k,e⟩ : ∃k,t+1=period*k := by
    let j := (t+1)%period
    let k := (t+1)/period
    have a : t+1=period*k+j := by unfold k j period;omega
    by_cases b : j=0
    · exact ⟨k,by omega⟩
    rw [a,interior u m _ _ (by omega) (by unfold j period;omega)] at h
    contradiction
  have a := (g.visits k).base
  rw [prior,if_neg (by unfold period at *;omega),←e,Nat.add_sub_cancel] at a
  rw [g.update,h,a]
  decide

end Rule30.Penta.Toll.Station.Driven
