import Rule30.QueueDialBearingResult
import Rule30.PentaChorusBound

/-! Stretch launch ages by fixed odd factors. The factor for each rank uses only static size bounds. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


def order (m r j : Nat) := j+3*(m+r*j)+8
def times (m r j : Nat) := 1+1001*2^order m r j
def scaled (m r j : Nat) (v : Word) := times m r j * launch j v

theorem stable (m r j : Nat) (v : Word) (l : v.length≤m+r*j) :
    scaled m r j v%2^Fast.precision j v=launch j v%2^Fast.precision j v := by
  have g : Fast.precision j v≤order m r j := by unfold Fast.precision order;omega
  obtain ⟨b,e⟩ := Nat.pow_dvd_pow 2 g
  rw [scaled,times,Nat.add_mul,Nat.one_mul,e]
  rw [show 1001*(2^Fast.precision j v*b)*launch j v=2^Fast.precision j v*(1001*b*launch j v)
    by ac_rfl,Nat.add_mul_mod_self_left]

private theorem ordered {t i j : Nat} {u v : Word}
    (f : t%2^Fast.precision i u=launch i u%2^Fast.precision i u)
    (g : t%2^Fast.precision j v=launch j v%2^Fast.precision j v)
    (h : Fast.precision j v≤Fast.precision i u) : j=i ∧ v=u := by
  have z := Nat.pow_dvd_pow 2 h
  rw [←Nat.mod_mod_of_dvd t z,f,Nat.mod_mod_of_dvd _ z] at g
  obtain rfl := Fast.position g
  exact ⟨rfl,((Fast.comparison ..).mp g).symm⟩

theorem unique {t i j : Nat} {u v : Word}
    (f : t%2^Fast.precision i u=launch i u%2^Fast.precision i u)
    (g : t%2^Fast.precision j v=launch j v%2^Fast.precision j v) : j=i ∧ v=u := by
  rcases Nat.le_total (Fast.precision j v) (Fast.precision i u) with h|h
  · exact ordered f g h
  obtain ⟨a,b⟩ := ordered g f h
  exact ⟨a.symm,b.symm⟩

variable (p : CTS.Program) (w : Word) (n : Nat)
def width := Penta.Chorus.width p
def level := order w.length (width p) (3*n)
def K := 2^(level p w n+3*n)
def age := Bearing.openAt p w n
def start := scaled w.length (width p) (3*n) (flow p w n)
def opening := (meter p w).row (start p w n)
def instant := 1+(meter p w).P*start p w n

theorem physical : opening p w n=frame (bed p w) (instant p w n) := by
  rw [instant,Ruler.add];rfl

theorem size : (flow p w n).length≤w.length+width p*(3*n) :=
  Nat.le_trans (Penta.Chorus.extent ..)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (width p) (show n≤3*n by omega)) _)

theorem parse (k : Nat) (v : Word) :
    (meter p w).parse (opening p w n) k v=true ↔ k=3*n ∧ v=flow p w n := by
  rw [opening,Clock.parse,Clock.test,show (meter p w).E=0 from rfl,Nat.zero_add]
  have h := stable _ _ _ _ (size p w n)
  exact ⟨unique h,by rintro ⟨rfl,rfl⟩;exact h⟩

theorem room : 0<age p w n ∧ age p w n<K p w n := by
  have y := Queue.range (3*n) (flow p w n)
  have z := size p w n
  refine ⟨y.1,Nat.lt_of_le_of_lt y.2 ?_⟩
  have h : limit (3*n) (flow p w n)+1≤level p w n+3*n := by unfold limit level order;omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [Nat.pow_succ] at u
  have := Nat.two_pow_pos (limit (3*n) (flow p w n))
  unfold K;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
