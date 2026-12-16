import Rule30.DoubleRelayBobbinTrackSwitchbackForkPairs

/-! The detector authenticates every choice of physical port. At each
such visit a one-cell edit can independently steer both the following
question and its physical announcement. The edit is optional. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def install (w : Waits) (j : Nat) (b : Bool) (east : Row) : Row := fun k=>
  if k<site b then contact b (wire w j) (k-site b) else east (k-site b)
def edit (x : Row) (b v : Bool) : Row := fun k=>if k=site b then v else x k

variable {w : Waits} {j : Nat}

theorem ready (w : Waits) (j : Nat) (b : Bool) (east : Row) :
    Open w j (install w j b east) b := by
  intro k h
  rw [view,install,if_pos (by omega),show site b+k-site b=k by omega]

theorem free (w : Waits) (j : Nat) (b : Bool) (east : Row) {k : Int} (l : 0≤k) :
    install w j b east (site b+k)=east k := by
  rw [install,if_neg (by omega),show site b+k-site b=k by omega]

theorem shared (a : Open w j x b) (g : Open w j y b) {k : Int} (l : k<site b) :
    x k=y k := by
  have p := (a (k-site b) (by omega)).trans (g (k-site b) (by omega)).symm
  rwa [view,view,show site b+(k-site b)=k by omega] at p

theorem edited (a : Open w j x b) (v : Bool) : Open w j (edit x b v) b :=
  fresh a (fun k l=>if_neg (by omega))

theorem initial (a : Open w j x b) (d : Bool) (t : Nat) (v : Bool)
    (l : t<anchor w j b 0+124199) :
    Heard d x t v ↔ v=x (site b) ∧ t=anchor w j b 0+start v := by
  rw [identify a]
  constructor
  · rintro ⟨n,rfl,rfl⟩
    by_cases z : n=0
    · subst n;exact ⟨rfl,rfl⟩
    have h := farther w j b (Nat.pos_of_ne_zero z)
    unfold date at l
    omega
  rintro ⟨rfl,rfl⟩
  exact ⟨0,rfl,rfl⟩

def appointment (w : Waits) (j : Nat) (b v : Bool) :=
  left b+27757+41082*w j+due v
def announcement (w : Waits) (j : Nat) (b v : Bool) :=
  left b+27757+41082*w j+start v

theorem steer (a : Open w j x b) (v : Bool) :
    let y := edit x b v
    (∀i : Int,i≠site b → y i=x i) ∧
    y (site b)=v ∧
    Open w (j+1) (run y (appointment w j b v)) v ∧
    announcement w j b v+distance v+6743+4122≤appointment w j b v ∧
    ∀d t r,t<appointment w j b v →
      (Heard d y t r ↔ r=v ∧ t=announcement w j b v) := by
  intro y
  have e : y (site b)=v := if_pos rfl
  have h : Open w j y b := edited a v
  have q : value w j y b 0=v := e
  have g : appointment w j b v=anchor w j b 0+due v := rfl
  have p : announcement w j b v=anchor w j b 0+start v := rfl
  refine ⟨fun _ s=>if_neg s,e,?_,?_,?_⟩
  · have m := contactAt h 0
    rw [time,q] at m
    exact m
  · rw [g,p]
    have := ahead v
    omega
  intro d t r l
  have u : due v<124199 := by cases v <;> decide
  rw [g] at l
  rw [initial h _ _ _ (by omega),e,p]
  by_cases s : r=v
  · rw [s]
  exact iff_of_false (fun z=>s z.1) (fun z=>s z.1)

/-- The selected bit, with no intervention, feeds the next announcement. -/
theorem ordinary (a : Open w j x b) :
    let v := x (site b)
    Open w (j+1) (run x (appointment w j b v)) v ∧
    ∀d t r,t<appointment w j b v →
      (Heard d x t r ↔ r=v ∧ t=announcement w j b v) := by
  have e : edit x b (x (site b))=x := by
    funext k
    rw [edit]
    split
    next h => rw [h]
    rfl
  have g := steer a (x (site b))
  dsimp only at g
  rw [e] at g
  exact ⟨g.2.2.1,g.2.2.2.2⟩

theorem diverge (w : Waits) (j : Nat) (b : Bool) :
    appointment w j b false+22=appointment w j b true ∧
      site false+22=site true ∧
      announcement w j b true+41787=announcement w j b false := by
  unfold appointment announcement
  exact ⟨Nat.add_assoc _ 95846 22,by decide,Nat.add_assoc _ 21072 41787⟩

def input (east : Row) := install id 0 true east

theorem growing (east : Row) (d : Bool) :
    let x := input east
    (∀n,Open id (n+1) (run x (time id 0 x true n)) (value id 0 x true n)) ∧
    (∀k,∀n,k≤n → time id 0 x true n+k<time id 0 x true (n+1)) ∧
    (∀t v,Heard d x t v ↔ ∃n,t=date id 0 x true n ∧ value id 0 x true n=v) ∧
    (∀t v,Heard d x t v → ∃u,NextPair d x t u (sampleAt x t v)) := by
  intro x
  have a : Open id 0 x true := ready _ _ _ _
  exact ⟨fun n=>by simpa using contactAt a n,unbounded _ (fun _=>Nat.le_refl _) _ _ _,
    identify a d,fun _ _ h=>(echo a h).2⟩

end Rule30.TrackChime.Switchback.Fork
