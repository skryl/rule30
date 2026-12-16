import Rule30.QueueDialCoastTrack

/-! Link every attempted read on each live round to the literal bit at the single continuous physical site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
variable (p : CTS.Program) (w : Word)
def seen (t : Nat) := run ((Bearing.code p).row w) t (position p w t)
def angle (t : Nat) := (78+position p w t-↑t)%143

theorem initial : angle p w 0=77 := by rw [angle,origin];decide

theorem phase (g : w≠[]) (t : Nat) :
    angle p w (t+1)=if position p w (t+1)=position p w t then (angle p w t-1)%143
      else angle p w t := by
  have f := continuous p w g t
  unfold angle;split <;> omega

def one (n k : Nat) := stamp p w n+early (H p w n) k
def two (n k : Nat) := stamp p w n+late (H p w n) k

def observed (n k : Nat) (c : Bool) :=
  k<4*H p w n ∧ (∀j<k,seen p w (one p w n j)=seen p w (two p w n j)) ∧
    seen p w (one p w n k)≠seen p w (two p w n k) ∧
    c=(seen p w (one p w n k)==Flare.bit (angle p w (one p w n k)))

variable (n : Nat) (g : w≠[])

theorem snapshot (s k : Nat) (l : s≤extra (H p w n))
    (e : drift (H p w n) (stops p w n) s=k) :
    seen p w (stamp p w n+s)=frame (current p w n) s (entry p w n-↑k) ∧
    Flare.bit (angle p w (stamp p w n+s))=rail (entry p w n-↑k) := by
  rw [seen,angle,interval p w n s l,e,current,←Ruler.add,Gauge.physical,←Nat.add_assoc,←stamp,
    frame,rail]
  have f : ↑(stamp p w n+s:Nat)+entry p w n-↑k=entry p w n-↑k+↑(stamp p w n+s:Nat) := by omega
  rw [f]
  exact ⟨rfl,Flare.same (by omega)⟩

include g
theorem contacts (k : Nat) (l : k≤stops p w n) :
    seen p w (one p w n k)=before (current p w n) (entry p w n) (H p w n) k ∧
    seen p w (two p w n k)=after (current p w n) (entry p w n) (H p w n) k ∧
    Flare.bit (angle p w (one p w n k))=rail (entry p w n-↑k) := by
  have f := fits p w n g
  have y := ticks (H p w n) k (by omega)
  have z := pair _ _ _ (width p w n) l
  have a := snapshot p w n _ _ (Nat.le_of_lt (Nat.lt_trans y.1 y.2)) z.1
  have b := snapshot p w n _ _ (Nat.le_of_lt y.2) z.2
  exact ⟨a.1,b.1,a.2⟩

theorem firstChange (k : Nat) (l : k<stops p w n) :
    seen p w (one p w n k)=seen p w (two p w n k) := by
  have y := contacts p w n g k (by omega)
  rw [y.1,y.2.1,clear p w n k l]

theorem changed :
    seen p w (one p w n (stops p w n))≠seen p w (two p w n (stops p w n)) := by
  have y := contacts p w n g _ (Nat.le_refl _)
  rw [y.1,y.2.1];exact crossed p w n

theorem inside (k : Nat) (l : k≤stops p w n) :
    stamp p w n≤one p w n k ∧ one p w n k<two p w n k ∧
    two p w n k<stamp p w (n+1) := by
  have f := fits p w n g
  have y := ticks (H p w n) k (by omega)
  have z := apart p w n
  unfold one two;omega

omit g in
theorem result (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    observed p w n k c ↔ k=stops p w n ∧ c=b := by
  have a : w≠[] := Gauge.prior p w n (by rw [y];simp) 0 (Nat.zero_le _)
  have d := contacts p w n a _ (Nat.le_refl _)
  have e : (seen p w (one p w n (stops p w n))==
      Flare.bit (angle p w (one p w n (stops p w n))))=b := by
    rw [d.1,d.2.2,before,stop,raw p w n b v y]
  constructor
  · rintro ⟨_,m,l,h⟩
    rcases Nat.lt_trichotomy k (stops p w n) with s|s|s
    · exact False.elim (l (firstChange p w n a k s))
    · rw [s,e] at h;exact ⟨s,h⟩
    exact False.elim (changed p w n a (m _ s))
  rintro ⟨rfl,rfl⟩
  exact ⟨fits p w n a,firstChange p w n a,changed p w n a,e.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
