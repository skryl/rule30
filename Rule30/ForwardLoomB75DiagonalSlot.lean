import Rule30.ForwardLoomB75DiagonalLine

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! A single command slot of 2^20 ticks reads all three live states. -/

open Rule30.TrackChime.Trio (State latch)
open Rule30.TrackChime.Beat (Kind silent short brief empty)
open TagRelay.Sixteen.Switch (Table)
open Beacon (Blank)
open Beacon.Long (test count)

structure Policy where
  next : Kind → State → Bool → State
  closed : ∀h b, next h 3 b=3

def standard : Policy := ⟨latch,by decide +kernel⟩

/-- Preserve the second match through any further phase-23 highs. -/
def stutter : Policy where
  next h s b := if h=3 ∧ s=2 then 2 else latch h s b
  closed := by decide +kernel

def recover (p : Policy) (h : Kind) (i : Nibble) : State :=
  if i=12 then p.next h 0 false else if i=10 then p.next h 0 true else
  if i=13 then p.next h 1 false else if i=6 then p.next h 1 true else
  if i=14 then p.next h 2 false else if i=8 then p.next h 2 true else 3

def pad := [1240,1240,1240,1240].map command
def inverse (i : Nibble) : Nibble :=
  [7,13,2,1,0,10,14,4,8,6,11,5,12,3,9,15][i.val]!

theorem back (i : Nibble) : Sequence.eval pad (inverse i)=i := by
  rw [pad,Sequence.eval_map]
  decide +revert +kernel

theorem cost : Sequence.size pad=493328 := rfl

theorem tiny (c : Command) (m : c∈pad) : brief c := by
  simp only [pad,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,or_self] at m
  subst c
  exact ⟨by decide,short⟩

def table (p : Policy) (h : Kind) : Table := fun i => inverse (encode (recover p h i))

theorem decode (p : Policy) (h : Kind) (s : State) (b : Bool) :
    recover p h (result (encode s) b)=p.next h s b := by
  rcases ((by decide +kernel : ∀s : State,s=0 ∨ s=1 ∨ s=2 ∨ s=3) s) with rfl|rfl|rfl|rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  rw [p.closed]
  cases b <;> rfl

theorem update (p : Policy) (h : Kind) (s : State) (b : Bool) :
    Sequence.eval pad (table p h (result (encode s) b))=encode (p.next h s b) := by
  rw [table,back,decode]

def slot (p : Policy) (h : Kind) (y : Row) := issue ((Bridge.compile (table p h)).tape (Sequence.lay pad y))

variable {p : Policy} {h : Kind} {x y : Row} {i : Nibble} {s : State} {t : Nat}

theorem slotSame (p : Policy) (h : Kind) {j : Int} (a : j<0)
    (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    slot p h x j=slot p h y j := by
  apply same a
  intro u q b
  apply (Bridge.compile (table p h)).same b
  intro v d c
  apply Sequence.same pad c
  intro k e f
  rw [cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem step (g : Ready x (slot p h y) (encode s)) :
    Ready (run x 1048576) y (encode (p.next h s (sample x))) := by
  have a := regenerated g
  have d := Bridge.update (table p h) a
  have b := Sequence.send d
  rw [←run_add,←run_add,update,cost] at b
  exact b

theorem blank (g : Ready x (slot p h y) i) : Blank x :=
  empty (z:=plate) (n:=1081) (y:=(Bridge.compile (table p h)).tape
    (Sequence.lay pad y)) g (by decide)

theorem detector (g : Ready x (slot p h y) (encode s)) (b : Blank (run x 1048576))
    (dense : Bool) (a : t<1048576) :
    test count dense x t ↔ s=3 ∧ t=15679 := by
  have u := regenerated g
  have d := Bridge.update (table p h) u
  have f := Beacon.Long.complete (table p h) u
  change Beacon.Long.Frame count (run x 13570) 541678 (result (encode s) (sample x)) at f
  have e := silent tiny d (by rw [←run_add,←run_add,cost]; exact b) dense
  by_cases j : t<13570
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,flag]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [cost];omega)) (by omega)

end Rule30.ForwardLoom.B75.Diagonal
