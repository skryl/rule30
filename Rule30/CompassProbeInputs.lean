import Rule30.CompassProbeChoice
import Rule30.CompassSwitchFeedback

/-!
Two ordinary input cells vary the first write and a later target.
All four combinations are finite patches with the same two periods.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

def twin (s : Nat) := Switch.flip seed (loc s)
def arm (s : Nat) (b : Bool) := if b then twin s else seed
def trial (s u : Nat) (b c : Bool) : Row :=
  if c then Switch.flip (arm s b) (loc u) else arm s b

def patchBits (s u : Nat) (b c : Bool) (i : Nat) :=
  if i=u then c else if i=s then b else false

def program (s u : Nat) (b c : Bool) := word (patchBits s u b c) (u+1)

variable {x y : Row} {s u n m d e : Nat}

theorem switched (x : Row) (s : Nat) : Rightmost (Switch.flip x (loc s)) x (loc s) := by
  constructor
  · rw [Switch.flip,if_pos rfl];cases x (loc s) <;> decide
  intro j hj
  rw [Switch.flip,if_neg (by omega)]

theorem arm.edge (s : Nat) : Rightmost (arm s true) seed (loc s) := switched _ _

theorem trial.edge (s u : Nat) (b : Bool) :
    Rightmost (trial s u b true) (arm s b) (loc u) := switched _ _

theorem trial.above (s u : Nat) (b c : Bool) : Above (trial s u b c) (arm s b) u := by
  cases c with
  | false => exact fun _ _ => rfl
  | true => exact (edge ..).2

theorem trial.at (s u : Nat) (b c : Bool) :
    trial s u b c (loc u)=(arm s b (loc u) ^^ c) := by
  cases c <;> simp [trial,Switch.flip]

theorem arm.at (s : Nat) (b : Bool) : arm s b (loc s)=(seed (loc s) ^^ b) := by
  cases b <;> simp [arm,twin,Switch.flip]

theorem trial.input (p : s<u) (b c : Bool) : code.row (program s u b c)=trial s u b c := by
  rw [program,word.put (by intro i hi;simp [patchBits,show i≠u by omega,show i≠s by omega])]
  funext j
  by_cases a : j=loc u
  · rw [a,put.at,trial.at,show arm s b (loc u)=seed (loc u) by
      cases b <;> simp [arm,twin,Switch.flip,show loc u≠loc s by unfold loc;omega],
      seed.below _ (by unfold loc;omega)]
    simp [patchBits]
  have g : trial s u b c j=arm s b j := by cases c <;> simp [trial,Switch.flip,a]
  rw [g]
  by_cases z : j=loc s
  · rw [z,put.at,arm.at,seed.below _ (by unfold loc;omega)]
    simp [patchBits,show s≠u by omega]
  rw [show arm s b j=seed j by cases b <;> simp [arm,twin,Switch.flip,z]]
  by_cases hi : -13≤j
  · exact put.ready _ _ hi
  obtain ⟨i,rfl⟩ : ∃ i, j=loc i := ⟨(-14-j).toNat,by unfold loc;omega⟩
  rw [put.at,seed.below _ (by omega)]
  simp [patchBits,show i≠u by unfold loc at a;omega,show i≠s by unfold loc at z;omega]

theorem trial.only (s u : Nat) (b c : Bool) (j : Int) (p : j≠loc s) (q : j≠loc u) :
    trial s u b c j=seed j := by
  cases b <;> cases c <;> simp [trial,arm,twin,Switch.flip,p,q]

theorem trial.write (p : s<u) (b c : Bool) :
    written (trial s u b c) n d s=(written seed n d s ^^ b) := by
  obtain ⟨h,a⟩ := (trial.above s u b c).earlier p
  rw [h.output.mpr a]
  cases b with
  | false => simp [arm]
  | true =>
    have g : Above (arm s true) seed s := (arm.edge s).2
    have e : written (arm s true) n d s≠written seed n d s :=
      fun q => (arm.edge s).1 (g.output.mp q)
    rw [Bool.xor_true]
    exact (show ∀ i j : Bool, i≠j → i=(!j) by decide) _ _ e

theorem trial.old (s u : Nat) (b c : Bool) :
    raw (trial s u b c) m u (wait s)=(raw (arm s b) m u (wait s) ^^ c) := by
  cases c with
  | false => simp [trial]
  | true =>
    have h := front (edge s u b) (32*m+wait s)
    rw [raw.view,raw.view,launch,launch,← add,← add,Bool.xor_true]
    exact (show ∀ i j : Bool, i≠j → i=(!j) by decide) _ _ h.1

end Rule30.Rotor.Front.Pair.Compass.Probe
