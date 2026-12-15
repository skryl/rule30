import Rule30.CompassGrowthHandoff

/-!
The extra distance between the gates gives individual increments
of X with Y zero. The last old-tap test is also the first test of
this interval, even when the two writes occur on the same tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Deck
open Ruler (frame)

variable (d : Deck)

def gain (j : Nat) := d.total (j+1)-d.total j
def bridge (j i : Nat) : Point := ⟨j,false,d.finish j+i⟩

theorem gap (j : Nat) : d.finish j + d.gain j=d.finish (j+1) := by
  have := d.nondecreasing j
  rw [d.fixed,d.fixed,gain]
  omega

theorem during {j i : Nat} (u : i≤d.gain j) : d.Valid (d.bridge j i) := by
  change d.start≤d.finish j+i ∧ d.finish j+i≤d.finish (j+1)
  have := d.gap j
  have := (d.bounds j).2.1
  omega

theorem bridge_read {j i : Nat} (u : i≤d.gain j) :
    let p := d.bridge j i
    let r := d.tap (j+1)
    d.x p=d.total j+i ∧ d.y p=0 ∧ d.row p r=false ∧
      d.row p (r+2)=decide (i=d.gain j) ∧ frame (d.row p) 1 r=d.row p (r+2) := by
  obtain ⟨a,b,c⟩ := d.grow (d.during u) rfl
  have x : d.x (d.bridge j i)=d.total j+i := by
    change d.finish j+i-d.start=_
    rw [d.fixed];omega
  have y : d.y (d.bridge j i)=0 := by change d.finish j-(d.finish j+i)=0;omega
  refine ⟨x,y,a,b.trans (decide_eq_decide.mpr ?_),c⟩
  have := d.nondecreasing j
  change d.x (d.bridge j i)=d.total (j+1) ↔ _
  rw [x,gain];omega

theorem increment {j i : Nat} (u : i<d.gain j) :
    let p := d.bridge j i
    let q := d.bridge j (i+1)
    d.next p=q ∧ d.cost p=1 ∧ frame (d.row p) 1=d.row q ∧
      d.x q=d.x p+1 ∧ d.y p=0 ∧ d.y q=0 := by
  have e : (d.bridge j i).age<d.finish (d.bridge j i).control := by
    change d.finish j+i<d.finish (j+1)
    have := d.gap j
    omega
  obtain ⟨a,b⟩ := d.unit e
  have n : d.next (d.bridge j i)=d.bridge j (i+1) := b
  have t := d.step (d.during (Nat.le_of_lt u))
  rw [a,n] at t
  obtain ⟨x,y,_⟩ := d.bridge_read (Nat.le_of_lt u)
  obtain ⟨x',y',_⟩ := d.bridge_read (show i+1≤d.gain j from u)
  exact ⟨n,a,t,by rw [x',x,Nat.add_assoc],y,y'⟩

theorem joined (j : Nat) :
    let p := d.bridge j 0
    let r := d.tap j
    let w := d.tap (j+1)
    d.row p (r+2)=true ∧ frame (d.row p) 1 r=true ∧
      frame (d.row p) 1 w=decide (d.gain j=0) := by
  have g : d.Gate (d.bridge j 0) j false := d.sender (d.during (Nat.zero_le (d.gain j))) (Nat.le_refl _)
  have f : d.row (d.bridge j 0) (d.tap j+2)=true :=
    g.zero.trans (decide_eq_true rfl)
  obtain ⟨_,_,_,a,b⟩ := d.bridge_read (Nat.zero_le (d.gain j))
  exact ⟨f,by rw [g.write,g.bit,f];rfl,b.trans (a.trans (decide_eq_decide.mpr eq_comm))⟩

theorem closing_bridge (j : Nat) :
    d.bridge j (d.gain j)=d.last j false ∧
    d.next (d.bridge j (d.gain j))=d.entry (j+1) true := by
  have e : d.bridge j (d.gain j)=d.last j false := by
    rw [bridge,d.gap];rfl
  rw [e,next]
  exact ⟨rfl,if_pos rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Deck
