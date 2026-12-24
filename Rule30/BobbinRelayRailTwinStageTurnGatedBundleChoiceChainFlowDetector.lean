import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowHit

/-! Two scheduled cells recognize divisibility. The first low of one track enables a read of the other 780 ticks later and 340 sites to the west. No input length or guessed quotient is used to set the gates. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {f : Tape → Tape} {n B i d r : Nat}

def date (d r : Nat) := (14865+1140*d)*r
def place (d r : Nat) : Int := 408-↑((6931+547*d)*r : Nat)

def event (y : Row) (d r : Nat) := Rule30.run y (date d r) (place d r)
def answer (y : Row) (d r : Nat) := Rule30.run y (date d r+780) (place d r-340)

theorem slots (y : Row) (d r : Nat) :
    event y d r=front y (constant d) r r ∧ answer y d r=probe y (constant d) r r := by
  have w := motion d r
  dsimp only [event,answer,front,probe,date,place]
  rw [w.1,w.2,rate,size,span]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
  constructor <;> congr 1 <;> omega

def first (y : Row) (d r : Nat) := (∀a<r,event y d a=true) ∧ event y d r=false

theorem firstAt (p : Supports f n B i 0) (h : 0<d) :
    first (row f n B 0 (constant d)) d (hit d i) := by
  constructor
  · intro a l
    have z := beforeHit h l
    rw [(slots _ _ _).1,(screen p (constant d) a).1 _ (Nat.le_of_lt z)]
    exact bne_iff_ne.mpr (Nat.ne_of_lt z)
  have a := (screen p (constant d) (hit d i)).1
  rw [(atHit h i).1,←hit] at a
  rw [(slots _ _ _).1,a _ (Nat.le_refl _)]
  exact bne_self_eq_false _

theorem unique {y : Row} {a b : Nat} (l : first y d a) (v : first y d b) : a=b := by
  rcases Nat.lt_trichotomy a b with u|u|u
  · have h := v.1 a u; rw [l.2] at h;contradiction
  · exact u
  have h := l.1 b u;rw [v.2] at h;contradiction

theorem detector (p : Supports f n B i 0) (h : 0<d) :
    answer (row f n B 0 (constant d)) d (hit d i)=true ↔ i%d=0 := by
  have a := (screen p (constant d) (hit d i)).2.1
  rw [(atHit h i).1,←hit] at a
  rw [(slots _ _ _).2,a _ (by unfold credit;omega),←exactHit h i]
  cases state (constant d) 0 (hit d i) <;> simp [credit]

theorem yes (p : Supports f n B i 0) (h : 0<d) :
    let y := row f n B 0 (constant d)
    (∃r, first y d r ∧ answer y d r=true) ↔ d ∣ i := by
  have t := firstAt p h
  rw [Nat.dvd_iff_mod_eq_zero,←detector p h]
  constructor
  · rintro ⟨r,a,b⟩
    rw [unique a t] at b
    exact b
  exact fun w => ⟨_,t,w⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
