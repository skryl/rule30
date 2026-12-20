import Rule30.BobbinRelayRailTwinStageRaceOpposedInput

/-!
Scalable source. The two reference records use the independent
one-cell pins of Turn.source. The new input retimes its finite
eastern prefix. The retiming depth depends on k and r alone.
Retiming may spread those pins across many initial cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def cut (k m : Nat) := Turn.last k m+1
def trim (k r : Nat) := Turn.back false k r
def front (a : Bool) (k m r : Nat) := Turn.front a k m+trim k r
def back (b : Bool) (k m r : Nat) := Turn.back b k m-trim k r
def east (a b : Bool) (k : Nat) := steps (Turn.source a b k) 13
def input (a b : Bool) (k m r : Nat) (s : Tape) :=
  retime (east a b k) (cut k m) (trim k r) s

def outcome (a b : Bool) (k m r : Nat) := value (front a k m r) (back b k m r) a
def flag (a b : Bool) (k m r : Nat) := tag (back b k m r) a

theorem large (k m : Nat) : 2≤cut k m := by unfold cut Turn.last;omega
theorem room (a : Bool) (k m r : Nat) : 3≤front a k m r := by
  unfold front Turn.front;omega

variable {k m r : Nat}

theorem bounds (l : r≤m) (k : Nat) (b : Bool) : trim k r≤Turn.back b k m := by
  cases b <;> simp [trim,Turn.back,Stage.rate] <;> omega

theorem sizes (l : r≤m) (a b : Bool) (k : Nat) :
    front a k m r=154*k+67+(159+a.toNat)*m+30*r ∧
    back b k m r=b.toNat*k+30*(m-r) := by
  cases b <;> simp [front,back,trim,Turn.front,Turn.back,Turn.speed,Stage.rate,Bool.toNat] <;> omega

theorem material (a b : Bool) (k m r : Nat) (s : Tape) :
    drop (input a b k m r s) (cut k m)=supply s := Rec.tail _ _ _

theorem joint (l : r≤m) (a b : Bool) (k : Nat) (s : Tape) :
    Joint (steps (input a b k m r s) 2) (cut k m)
      (front a k m r) (back b k m r) a :=
  prepared (large _ _) (Turn.always a b k m) (bounds l k b) s

theorem generated (l : r≤m) (a b : Bool) (k : Nat) (s : Tape) :
    let x := input a b k m r s
    x (Turn.last k m)=true ∧
    Rule30.run (row x) 1 (1-↑(Turn.last k m))=(back b k m r==0) := by
  obtain ⟨c,e⟩ := contact (n:=Turn.last k m) (joint l a b k s)
  rw [←run_eq] at e
  exact ⟨c,e⟩

theorem execute (l : r≤m) (a b : Bool) (k : Nat) (s : Tape) :
    let x := steps (input a b k m r s) 512
    Primed x (cut k m+713) pulse (15*outcome a b k m r) (Turn.lead (flag a b k m r)) ∧
    drop x (cut k m+713)=s :=
  transfer (large k m) (room a k m r) (joint l a b k s) (material a b k m r s)

theorem choose (a b : Bool) (p : 0<k) (m : Nat) :
    outcome a b k m m=(if b then 154*k+67+(189+a.toNat)*m-(!a).toNat else 0) ∧
    flag a b k m m=(!b || a) := by
  obtain ⟨f,q⟩ := sizes (Nat.le_refl m) a b k
  rw [outcome,value,flag,tag,q,f]
  cases a <;> cases b <;> simp [Bool.toNat,show k≠0 by omega] <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
