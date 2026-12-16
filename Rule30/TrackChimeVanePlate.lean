import Rule30.TrackChimeVaneLive

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! A one-shot input followed by physical storage. The west program
is stationary and identical before and after the live contact. State 2
is the initial armed state, 0 the quiet terminal and 3 the loud terminal.
A separate half-bit always changes so the moving clock keeps running. -/

open Rule30.TagRelay.Sixteen.Switch (Table)
open Trio (State)
open Beat (silent empty)
open Beacon (Blank)
open Beacon.Long (test count)

def remembered (a : Bool) : State := if a then 3 else 0
def next (d : Bool) (s : State) (a : Bool) :=
  if !d && s==2 then remembered a else s

def table : Table := fun i =>
  let v := Octet.recover 1 2 i
  Octet.inverse (Octet.encode 2 (!v.1) (if i=13 then 0 else v.2))

def chamber (y : Row) := (Bridge.compile table).tape (Sequence.lay Octet.pad y)
def setup (y : Row) := Octet.issue (chamber y)

variable {x y : Row} {d : Bool} {s : State} {t : Nat}

theorem update (d a : Bool) (s : State) :
    Sequence.eval Octet.pad (table (Octet.result (Octet.encode 2 d s) a))=
      Octet.encode 2 (!d) (next d s a) := by
  simp only [table,Octet.back]
  decide +revert +kernel

theorem same {j : Int} (l : j<0) (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    setup x j=setup y j := by
  apply Octet.same l
  intro u p b
  apply (Bridge.compile table).same b
  intro v d c
  apply Sequence.same Octet.pad c
  intro k e f
  rw [Octet.cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem step (g : Ready x (setup y) (Octet.encode 2 d s)) :
    Ready (run x 1048576) y (Octet.encode 2 (!d) (next d s (Octet.sample x))) := by
  have a := Octet.returned (y:=chamber y) g (Octet.valid _ _ _)
  have landed := Bridge.update table (y:=Sequence.lay Octet.pad y) a
  have b := Sequence.send (cs:=Octet.pad) (y:=y) landed
  rw [←run_add,←run_add,update,Octet.cost] at b
  exact b

theorem blank (g : Ready x (setup y) (Octet.encode 2 d s)) : Blank x :=
  empty (z:=Octet.plate) (n:=1157) (y:=chamber y) g (by decide)

theorem detector (g : Ready x (setup y) (Octet.encode 2 d s)) (b : Blank (run x 1048576))
    (dense : Bool) (a : t<1048576) :
    test count dense x t ↔ (d=false ∧ s=3) ∧ t=16671 := by
  have u := Octet.returned (y:=chamber y) g (Octet.valid _ _ _)
  have landed := Bridge.update table (y:=Sequence.lay Octet.pad y) u
  have f := Beacon.Long.complete table (y:=Sequence.lay Octet.pad y) u
  change Beacon.Long.Frame count (run x 14562) 541678
    (Octet.result (Octet.encode 2 d s) (Octet.sample x)) at f
  have e := silent Octet.tiny landed (by rw [←run_add,←run_add,Octet.cost]; exact b) dense
  by_cases j : t<14562
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,Octet.flag]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [Octet.cost];omega)) (by omega)

end Rule30.TrackChime.Vane
