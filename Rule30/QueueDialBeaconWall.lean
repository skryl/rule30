import Rule30.QueueDialBeaconSeed

/-! External unit-speed timing signals. Chase a half-speed marker on
the first raw high at site zero. First contact installs a reflector.
The position is a geometric proof parameter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 650000

structure Wall where
  dist : Nat
  placed : Nat

def Wall.active (q : Wall) (t : Nat) := q.placed≤t+q.dist
def Wall.width (q : Wall) := q.dist+q.dist

def half (u : Nat) := (u+1)/2
def fifths (u : Nat) := (2*u+4)/5

theorem gait (t : Nat) :
    half (t+1)=half t+(if t%2=0 then 1 else 0) ∧
    fifths (t+1)=fifths t+(if t%5=0 ∨ t%5=2 then 1 else 0) := by
  unfold half fifths
  constructor
  · split <;> omega
  have f : (t%5=0 ∨ t%5=2) ↔ (2*t+4)%5≥3 := by
    have g : t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
    rw [Nat.add_mod,Nat.mul_mod 2 t 5]
    rcases g with a|a|a|a|a <;> rw [a] <;> decide
  simp only [f];split <;> omega

def form (motion : Nat → Nat) (t u : Nat) (q : Wall) :=
  motion (u+q.dist)=q.dist ∧ (∀k<q.dist,k<motion (u+k)) ∧ q.placed=t+u+q.dist

theorem equal (t u : Nat) (q : Wall) :
    form half t u q ↔ q=⟨u,t+u+u⟩ := by
  rcases q with ⟨a,b⟩
  simp only [form,half,Wall.mk.injEq]
  constructor
  · rintro ⟨e,f,g⟩
    by_cases l : u<a
    · have := f u l;omega
    omega
  exact fun h => ⟨by omega,fun k l => by omega,by omega⟩

theorem slower (t a : Nat) (q : Wall) :
    form fifths t (12*a) q ↔ q=⟨8*a,t+12*a+8*a⟩ := by
  rcases q with ⟨i,j⟩
  simp only [form,fifths,Wall.mk.injEq]
  constructor
  · rintro ⟨e,f,g⟩
    by_cases l : 8*a<i
    · have := f _ l;omega
    omega
  exact fun h => ⟨by omega,fun k l => by omega,by omega⟩

def armed (d : Nat) (q : Wall) := form half 0 d q

theorem initial (d : Nat) : armed d ⟨d,d+d⟩ := (equal ..).mpr (by simp)

theorem readyAfter (d t : Nat) (q : Wall) (g : armed d q) :
    q.active (d+t) ∧ q.width=2*d := by
  rw [(equal ..).mp g]
  simp only [Wall.active,Wall.width];omega

def lap (q : Wall) (t u : Nat) :=
  q.active t ∧ t+u=t+q.dist+q.dist

def laps (q : Wall) (t : Nat) : Nat → Nat → Prop
  | 0,u => u=0
  | k+1,u => ∃a b,lap q t a ∧ laps q (t+a) k b ∧ u=a+b

theorem later (q : Wall) (t u : Nat) (g : q.active t) : q.active (t+u) := by
  unfold Wall.active at *;omega

theorem measured (q : Wall) (t k u : Nat) (g : q.active t) :
    laps q t k u ↔ u=q.width*k := by
  induction k generalizing t u with
  | zero => simp [laps]
  | succ k ih =>
    rw [laps,Nat.mul_succ]
    constructor
    · rintro ⟨a,b,⟨_,h⟩,f,rfl⟩
      rw [(ih _ _ (later _ _ _ g)).mp f]
      unfold Wall.width;omega
    exact fun e => ⟨q.width,_,⟨g,by unfold Wall.width;omega⟩,
      (ih _ _ (later _ _ _ g)).mpr rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
