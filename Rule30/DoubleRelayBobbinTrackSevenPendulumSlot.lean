import Rule30.DoubleRelayBobbinTrackSevenSpareRun

/-! Alternating two listening states and three return states.
One return state reports a match, then sends the register back to
the idle listening state. The alternation also continues on matches. -/
namespace Rule30.TrackChime.Seven.Pendulum
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase)
open Spare (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open ForwardLoom.B75.Diagonal (issue result sample read pad cost tiny inverse back)
open Routing.Op (LeftEq)
open Beat (silent empty)
open Beacon (Blank)
open TagRelay.Sixteen.Switch (Table)
open Spare (out high)

def layout : Spare.Program where
  next _ s _ := s
  quiet _ := 2
  spare _ _ := rfl
  closed _ _ := rfl

def codeOf := Spare.encode layout 0

def update (a b : Nat) (r : Phase) (s : State) (v : Bool) : State :=
  if s=2 ∨ s=4 then 0 else if s=3 then 1 else
  if v then (if s=1 ∧ r.val=b then 4 else if r.val=a then 3 else 2)
  else if s=1 then 3 else 2

def recover (a b : Nat) (r : Phase) (i : Nibble) :=
  update a b r (Spare.swap 2 (out i)) (high i)

def table (a b : Nat) (r : Phase) : Table :=
  fun i => inverse (codeOf (recover a b r i))

def slot (a b : Nat) (r : Phase) (y : Row) :=
  issue ((Bridge.compile (table a b r)).tape (Sequence.lay pad y))

variable {a b : Nat} {r : Phase} {x y : Row} {s : State} {t : Nat}

theorem slotSame (a b : Nat) (r : Phase) {j : Int} (lt : j<0)
    (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    slot a b r x j=slot a b r y j := by
  apply ForwardLoom.B75.Diagonal.same lt
  intro u hj neg
  apply (Bridge.compile (table a b r)).same neg
  intro v d c
  apply Sequence.same pad c
  intro k e f
  rw [cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem physical (g : Ready x (slot a b r y) (Spare.encode layout 0 s)) :
    Ready (run x 1048576) y (codeOf (update a b r s (sample x))) := by
  have launch := ForwardLoom.B75.Diagonal.returned g (Spare.safe _)
  have d := Bridge.update (table a b r) launch
  have b := Sequence.send d
  have z := (Spare.label_ok (Spare.swap 2 s) (read x (Spare.encode layout 0 s))).1
  change out (result (Spare.encode layout 0 s) (read x (Spare.encode layout 0 s)))=Spare.swap 2 s at z
  rw [←run_add,←run_add,table,back,recover,z,Spare.inv,←(Spare.line (p:=layout) (r:=0) (s:=s) g).1,cost] at b
  exact b

theorem blank (g : Ready x (slot a b r y) i) : Blank x :=
  empty (z:=ForwardLoom.B75.Diagonal.plate) (n:=1081)
    (y:=(Bridge.compile (table a b r)).tape (Sequence.lay pad y)) g (by decide)

theorem detector (g : Ready x (slot a b r y) (Spare.encode layout 0 s)) (bx : Blank (run x 1048576))
    (dense : Bool) (lt : t<1048576) :
    test count dense x t ↔ s=4 ∧ t=15679 := by
  have u := ForwardLoom.B75.Diagonal.returned g (Spare.safe _)
  have d := Bridge.update (table a b r) u
  have f := Beacon.Long.complete (table a b r) u
  change Beacon.Long.Frame count (run x 13570) 541678 (result (Spare.encode layout 0 s) (read x (Spare.encode layout 0 s))) at f
  have e := silent tiny d (by rw [←run_add,←run_add,cost]; exact bx) dense
  by_cases j : t<13570
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,Spare.flag layout (r:=0)]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [cost];omega)) (by omega)

end Rule30.TrackChime.Seven.Pendulum
