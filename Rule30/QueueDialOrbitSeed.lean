import Rule30.QueueDialKiteResult

/-! Install just one high cell. Its absolute position encodes the input.
The stationary receiver is at site zero. A westward scout departs
from the high cell at tick zero and a westward chaser departs site
zero on its first high. Their first meeting starts the return stream. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def code : Encoding where
  left := Beacon.blank
  right := Beacon.blank
  start w := -↑(body w)
  data _ := [true]

theorem alone (w : Word) (i : Int) : code.row w i=decide (i= -↑(body w)) := by
  rw [Encoding.row]
  dsimp only [code]
  split
  · next h => simp [Beacon.blank,Period.read,show i≠ -↑(body w) by omega]
  split
  · next h =>
    rw [decide_eq_true (by simp at h;omega)]
    simp
  next h => simp [Beacon.blank,Period.read,show i≠ -↑(body w) by simp at h;omega]

theorem prepared (w : Word) : code.row w=Beacon.prepare w (body w) := by
  funext i;rw [alone,Beacon.lone]

theorem starts (w : Word) (d : Nat) : Beacon.trigger (code.row w) d ↔ d=body w := by
  rw [prepared,Beacon.first]

theorem injective {u v : Word} (h : code.row u=code.row v) : u=v := by
  have g := (starts u _).mpr rfl
  rw [h,starts] at g
  apply Pin.injective
  rw [←Beacon.opens u (body u) (Nat.le_refl _),←Beacon.opens v (body v) (Nat.le_refl _),
    ←prepared,←prepared,h,g]

def localRow (x : Row) (d : Nat) : Row := fun i => x (i-↑d)

theorem centered (w : Word) : localRow (code.row w) (body w)=Beacon.code.row [] := by
  rw [Beacon.encoded]
  funext i
  rw [localRow,alone,show Beacon.seed []=Pin.single by funext j;simp [Beacon.seed,Beacon.prepare,Beacon.delay,body,Ruler.origin],Pin.single]
  exact decide_eq_decide.mpr (by omega)

theorem relative (x : Row) (d t : Nat) (i : Int) :
    run (localRow x d) t i=run x t (i-↑d) := by
  simp only [localRow,Int.sub_eq_add_neg];exact Beacon.translated x (-(d:Int)) t i

def west (t : Nat) := (t+1)/2

theorem gait (t : Nat) : west (t+1)=west t+(if t%2=0 then 1 else 0) := by
  unfold west;split <;> omega

def meeting (d t : Nat) :=
  d≤t ∧ t-d=d+west t ∧ ∀r<t,d≤r → r-d<d+west r

theorem contact (d t : Nat) : meeting d t ↔ t=4*d := by
  unfold meeting west
  constructor
  · rintro ⟨h,e,g⟩
    by_cases a : 4*d<t
    · have := g _ a (by omega);omega
    omega
  rintro rfl;exact ⟨by omega,by omega,fun r h l => by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
