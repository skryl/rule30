import Rule30.ForwardLoomFunnelReader

/-! If the pin is low, even replacing the whole row to its east
at contact cannot disturb the beat. A high pin forces the first
failure at the stated time. -/
namespace Rule30.ForwardLoom.Funnel.Bridge
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Watched.Control.Seven.Edge.Sound (Break Rings face beat Quiet Ticks)

variable (s : Bridge) {k : Nat}

def wait (k : Nat) := s.ticks-cadence*k
def arrival (k : Nat) := s.wait k+delay s.ticks
def released (k : Nat) := run (s.initial k) (s.wait k)
def changed (k : Nat) (y : Row) (i : Nat) :=
  if i<s.wait k then run (s.initial k) i else run y (i-s.wait k)

theorem view (l : k≤s.horizon) :
    s.released k=run s.hub s.ticks := by
  have q : cadence*k≤s.ticks := Nat.mul_le_mul_left _ l
  rw [released,initial,←run_add,wait,Nat.add_sub_of_le q]

theorem common (l : k≤s.horizon) (i : Nat) (h : i≤s.wait k) :
    ¬Watched.alarm.fires (run (s.initial k) i) := by
  rw [initial,←run_add]
  apply before s.gate
  have q : cadence*k≤s.ticks := Nat.mul_le_mul_left _ l
  unfold wait at h
  omega

theorem normal (l : k≤s.horizon) (i : Nat) (h : i≤s.wait k) :
    face (run (s.initial k) i)=beat i := by
  have z : Quiet (s.initial k) i := fun j a => s.common l j (by omega)
  exact Watched.Control.Seven.Edge.Sound.normal (z.lower (s.restored l))

theorem clocked (l : k≤s.horizon) (i : Nat) (h : cadence*i≤s.wait k) :
    Ticks (run (s.initial k) (cadence*i)) :=
  (Watched.Control.Seven.Edge.Sound.tick (s.normal l _ h)).mpr (by unfold cadence;omega)

theorem low (l : k≤s.horizon) (e : s.released k s.pivot=false) :
    Rings (s.initial k) := by
  rw [s.view l] at e
  intro t
  rw [initial,←run_add,stop s.gate e]
  simp only [beat,Canal.ground,Canal.field,show (cadence*k+t)%13=t%13 by unfold cadence;omega]

theorem high (l : k≤s.horizon) (e : s.released k s.pivot=true) :
    Break (s.initial k) (s.arrival k+1) := by
  rw [s.view l] at e
  have q : cadence*k≤s.ticks := Nat.mul_le_mul_left _ l
  have z : cadence*k+s.arrival k=s.ticks+delay s.ticks := by unfold arrival wait;omega
  apply Watched.Control.Seven.Edge.Sound.failure (s.restored l)
  · refine ⟨?_,?_⟩
    · rw [initial,←run_add,z]
      exact (send s.gate e).1
    intro i hi
    rw [initial,←run_add]
    exact (send s.gate e).2 _ (by omega)
  · unfold arrival wait ticks cadence delay span
    omega
  unfold arrival delay span
  omega

theorem veto (l : k≤s.horizon) (y : Row)
    (h : ∀i<s.pivot,y i=s.released k i) (e : y s.pivot=false) :
    ∀i,face (s.changed k y i)=beat i := by
  have a : Gate y (level s.ticks) := by
    rw [s.view l] at h
    exact s.gate.free (fun i hi => h i (by unfold pivot;omega))
  have z : Quiet (s.initial k) (s.wait k) := fun j b => s.common l j (by omega)
  have g : Canal.Lower y 0 0 := by
    have f := z.lower (s.restored l)
    have v := f.phase (u:=0) (by unfold wait ticks cadence;omega)
    intro j
    rw [h _ (by unfold pivot level Canal.site;omega)]
    exact v j
  have b := Watched.Control.Seven.Edge.Sound.quiet g (Canal.absent (quiet (a.read e)))
  intro i
  rw [changed]
  split
  · exact s.normal l i (by omega)
  rename_i hi
  rw [b]
  simp only [beat,Canal.ground,Canal.field,show (i-s.wait k)%13=i%13 by
    unfold wait ticks cadence at hi ⊢;omega]

end Rule30.ForwardLoom.Funnel.Bridge
