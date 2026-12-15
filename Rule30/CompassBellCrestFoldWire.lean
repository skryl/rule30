import Rule30.CompassBellCrestFoldComplete
import Rule30.HiddenTileRestartReading

/-!
Each four binary source commands have one physical comparison
record. Its two inputs come from opposite tallies at the same
place. Filler records are ties. No inequality or equality test
appears in the installer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open HiddenTile

abbrev Letters := List (Bool×Bool)
def idle := (false,false)
def wait (k : Nat) := List.replicate k idle
def digit (p : Nat×Nat) := (high p,decide (p.2%2=1))
def field (p : Nat×Nat) := wait (front p)++digit p::wait (front p+1)
def wire (xs : Data) := xs.flatMap field
def plan : Nat → Data → Nat → Letters
  | 0,_,_ => []
  | h+1,xs,n => wire xs++wait (2*n)++plan h (down xs) (2*n)
def script (xs : Data) := plan (rounds xs) xs 1

def Flat (u : Letters) := ∀p∈u,p.1=p.2
def Event (u : Letters) (k : Nat) (b : Bool) :=
  ∃v w,u=v++(b,!b)::w ∧ Flat v ∧ v.length=k

variable {xs : Data} {p : Nat×Nat} {h k n : Nat} {b : Bool} {u v : Letters}

theorem Flat.join (e : Flat u) (g : Flat v) : Flat (u++v) := by
  intro p l
  exact (List.mem_append.mp l).elim (e p) (g p)

theorem idleFlat (i : Nat) : Flat (wait i) := by
  intro p l
  have g : p=idle := (List.mem_replicate.mp l).2
  rw [g];rfl

theorem fieldSize (p : Nat×Nat) : (field p).length=units p := by
  rw [field,wait,wait,List.length_append,List.length_cons,
    List.length_replicate,List.length_replicate,units]
  omega

theorem wireSize (xs : Data) : (wire xs).length=width xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (field p++wire xs).length=_
    rw [List.length_append,fieldSize,ih,width]

theorem fieldFlat (g : even p) : Flat (field p) := by
  apply (idleFlat _).join
  intro z e
  rcases List.mem_cons.mp e with rfl|l
  · unfold digit high;dsimp only;rw [show p.1%2=p.2%2 from g]
  exact idleFlat _ z l

theorem Tied.flat (e : Tied xs) : Flat (wire xs) := by
  induction xs with
  | nil => exact fun _ h => by contradiction
  | cons p xs ih =>
    exact (fieldFlat (e p (by simp))).join (ih (fun z h => e z (by simp [h])))

theorem Event.prepend (c : Event u k b) (e : Flat v) : Event (v++u) (v.length+k) b := by
  obtain ⟨q,r,rfl,g,rfl⟩ := c
  exact ⟨v++q,r,by rw [List.append_assoc],e.join g,List.length_append⟩

theorem Event.append (c : Event u k b) (v : Letters) : Event (u++v) k b := by
  obtain ⟨q,r,rfl,g,rfl⟩ := c
  exact ⟨q,r++v,by rw [List.append_assoc];rfl,g,rfl⟩

theorem Break.event (c : Break xs k b) : Event (wire xs) k b := by
  induction c with
  | @now p xs g =>
    have t : digit p=(high p,!high p) := by
      unfold digit high
      unfold even at g
      by_cases l : p.1%2=1
      · rw [decide_eq_true l,decide_eq_false (by omega)];rfl
      rw [decide_eq_false l,decide_eq_true (by omega)];rfl
    apply Event.append (u:=field p) (v:=wire xs)
    exact ⟨wait (front p),wait (front p+1),by rw [field,t],idleFlat _,List.length_replicate⟩
  | @later p xs k b g _ ih =>
    have z := ih.prepend (fieldFlat g)
    rw [fieldSize] at z
    exact z

theorem Found.event (c : Found xs n k b) (p : Within xs h) : Event (plan h xs n) k b := by
  induction c generalizing h with
  | @now xs n k b g =>
    cases h with
    | zero => exact False.elim ((Found.now (n:=n) g).diff p.base)
    | succ h => rw [plan];exact (g.event.append _).append _
  | @later xs n k b e f ih =>
    cases h with
    | zero => exact False.elim ((Found.later e f).diff p.base)
    | succ h =>
      have z := (ih p.next).prepend (e.flat.join (idleFlat (2*n)))
      rw [List.length_append,wireSize,wait,List.length_replicate] at z
      exact z

theorem Equal.flat (e : Equal xs) (h n : Nat) : Flat (plan h xs n) := by
  induction h generalizing xs n with
  | zero => exact fun _ l => by contradiction
  | succ h ih =>
    rw [plan];exact (e.tied.flat.join (idleFlat _)).join (ih e.smaller _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
