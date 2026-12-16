import Rule30.DoubleRelayBobbinTrackPostBuglePass
import Rule30.DoubleRelayBobbinTrackPostBugleLoop

/-! All candidate starts, from the gate tick through the end
of the round. The detector has no date, phase or bit parameter. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (Blank Frame found)

def point (d : Order) (v : Bool) := if v then 53183 else 87427+17982*d.waits

def path (d : Order) (y : Row) :=
  beginTurn d.admitHigh (wait d.waits (endTurn d.admitLow d.invert y))

variable {x y : Row} {v : Bool} {d : Order} {p : Plan} {n t : Nat}

theorem blank (g : gate x (lay d y) v) : Blank (run x 482) := by
  have h := start (y:=path d y) g
  unfold path beginTurn at h
  split at h <;> exact (ordinary h (by decide)).blank

theorem sections (g : gate x (lay d y) v) (u : Blank (run x (duration d+482))) :
    Clip (run x 482) 67628 (d.admitHigh && v) 52701 ∧
    Clip (run x 68110) (17982*d.waits+71000) (d.admitLow && !v) (17982*d.waits+19317) := by
  have h := start (y:=path d y) g
  unfold path at h
  have q := firstLeg h
  rw [←run_add] at q
  rw [show duration d+482=482+67628+(17982*d.waits+71000) by unfold duration;omega,
    run_add,run_add (run x (482+67628))] at u
  have w := waits q (closing (paused q) u)
  exact ⟨lead h (by rw [←run_add];exact w.blank),w⟩

theorem read (g : gate x (lay d y) v) (u : Blank (run x (duration d+482))) (dense : Bool)
    (l : t<duration d) :
    found true dense x t ↔ admits d v=true ∧ t=point d v := by
  have z := sections g u
  rcases (show t<482 ∨ (482≤t ∧ t<68110) ∨ 68110≤t by omega) with a|⟨a,b⟩|a
  · constructor
    · exact fun h => False.elim (Beacon.gap h a (by change 482≤t+5218;omega)
        (fun j r s => by rw [run_add]; exact z.1.blank j r s))
    rintro ⟨_,rfl⟩
    cases v <;> simp [point] at a <;> omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Beacon.shift,z.1.exact _ _ (by omega)]
    cases v <;> simp [point,admits] <;> omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Beacon.shift,z.2.exact _ _ (by unfold duration at l;omega)]
  cases v <;> simp [point,admits] <;> omega

theorem within (g : gate x (tape p 0) v) (n : Nat) (dense : Bool) (l : t<duration (p n)) :
    found true dense x (time p n+t) ↔
      admits (p n) (state p v n)=true ∧ t=point (p n) (state p v n) := by
  have u := blank (send (execute g (n+1)))
  rw [time,run_add,←run_add (run x (time p n))] at u
  rw [Beacon.shift]
  exact read (send (execute g n)) u _ l

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
