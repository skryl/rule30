import Rule30.TrackChimeOctetLogic

/-! A 2^20-tick stationary update with a fixed physical alarm.
Only the bridge is long enough to admit the alarm. Shorter turns
are excluded by the zero delimiter at the next turn. -/
namespace Rule30.TrackChime.Octet
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Beat (Kind Pin silent short brief empty)
open Trio (State)
open Beacon (Blank)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

def slot (h : Kind) (r q : Pin) (change : Bool) (y : Row) :=
  issue ((Bridge.compile (table h r q change)).tape (Sequence.lay pad y))

variable {h : Kind} {r q : Pin} {x y : Row} {i : Nibble} {s : State}
variable {d change : Bool} {n t : Nat} {z : Receiver}

theorem slotSame (h : Kind) (r q : Pin) (change : Bool) {j : Int} (a : j<0)
    (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    slot h r q change x j=slot h r q change y j := by
  apply same a
  intro u p b
  apply (Bridge.compile (table h r q change)).same b
  intro v d c
  apply Sequence.same pad c
  intro k e f
  rw [cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem step (l : r≠3) (g : Ready x (slot h r q change y) (encode r d s)) :
    Ready (run x 1048576) y (encode q (d ^^ change) (touch h r d s (sample x))) := by
  have a := returned g (valid r d s)
  have landed := Bridge.update (table h r q change) a
  have b := Sequence.send landed
  rw [←run_add,←run_add,update _ _ _ _ _ _ _ l,cost] at b
  exact b

theorem blank (g : Ready x (slot h r q change y) i) : Blank x :=
  empty (z:=plate) (n:=1157) (y:=(Bridge.compile (table h r q change)).tape
    (Sequence.lay pad y)) g (by decide)

theorem tiny (c : Command) (m : c∈pad) : brief c := by
  simp only [pad,waits,List.mem_map,List.mem_replicate] at m
  obtain ⟨k,⟨_,rfl⟩,rfl⟩ := m
  exact ⟨by decide,short⟩

theorem detector (g : Ready x (slot h r q change y) (encode r d s)) (b : Blank (run x 1048576))
    (dense : Bool) (a : t<1048576) :
    test count dense x t ↔ (d=false ∧ s=3) ∧ t=16671 := by
  have u := returned g (valid r d s)
  have landed := Bridge.update (table h r q change) u
  have f := Beacon.Long.complete (table h r q change) u
  change Beacon.Long.Frame count (run x 14562) 541678 (result (encode r d s) (sample x)) at f
  have e := silent tiny landed (by rw [←run_add,←run_add,cost]; exact b) dense
  by_cases j : t<14562
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,flag]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [cost];omega)) (by omega)

end Rule30.TrackChime.Octet
