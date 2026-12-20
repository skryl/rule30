import Rule30.TrackSpoolSpindleAxleDialMeterFoldParity

/-!
Every idle epoch reuses the same 31 sites. The apparatus executes
the parity mask on the normalized physical trit regardless of how many
full idle cycles were necessary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800

def stock (j : Int) : Row := fun i=>
  if i<j-175 then decide (i%2=0) else even.testBit (i-(j-175)).toNat
def mount (x : Row) (j : Int) (T : Nat) := board x (stock j) j T
def Okay (x : Row) (j : Int) (n : Nat) (v : Bool) :=
  At x j n v ∧ Has (frame x 102) (j-175) 31 even

variable {x : Row} {j : Int} {n k m T r : Nat} {v : Bool}

theorem installed (h : Pending x j (T+wait n v) true) (a : 12∣T) :
    Okay (frame (mount x j T) T) j n v := by
  obtain ⟨u,g⟩ := launched h a (stock j)
  refine ⟨u,?_⟩
  have z : Below (frame (frame (mount x j T) T) 102) (stock j) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [mount,g _ (by omega),target,if_pos l]
    exact fun i l=>u.drive (by unfold poll;omega)
  intro i l
  rw [z _ (by omega),stock,if_neg (by omega),show (j-175+↑i-(j-175)).toNat=i by omega]

theorem Okay.walk (h : Okay x j n v) (l : k<n)
    (s : Has (frame x (poll k)) (j-175) 31 (turn k)) (z : r≤96) :
    Has (frame x (poll k+r)) (j-175) 31 (roll (turn k) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact s
  | succ r ih =>
    have u := h.1.drive (k:=poll k+r) (by unfold poll;omega)
    rw [clock,show (poll k+r)%96=(6+r)%96 by unfold poll;omega] at u
    have a := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-175+↑(31:Nat)=j-144 by omega];exact u)
    have q := Dial.advance (b:=31) a 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at q
    intro i r
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [r,decide_true,Bool.true_and]
    exact q i r

theorem Okay.rotor (h : Okay x j n v) (l : k≤n) :
    Has (frame x (poll k)) (j-175) 31 (turn k) := by
  induction k with
  | zero => exact h.2
  | succ k ih =>
    have g := h.walk (k:=k) (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [returns,show poll k+96=poll (k+1) by unfold poll;omega] at g
    exact g

def readAt (k : Nat) := poll (64*k)
def fireAt (k : Nat) := readAt k+16
def endMark (k n : Nat) := decide (k=n)
def hit (k n : Nat) (v : Bool) := live (endMark k n) v
def command (x : Row) (j : Int) (p a : Bool) := Has x (j-175) 16 (marker p a)
def flip (x : Row) (j : Int) : Row := fun i=>if i=j-136 then !x i else x i

theorem Okay.ready (h : Okay x j (64*n) v) (l : k≤n) :
    Has (frame x (readAt k)) (j-175) 47 (input (parity k) (endMark k n) v) := by
  have w := h.rotor (k:=64*k) (by omega)
  rw [half] at w
  refine w.append (m:=16) (b:=phase (endMark k n) v) ?_
  rw [show j-175+↑(31:Nat)=j-144 by omega,phase,endMark]
  split
  next a =>
    rw [decide_eq_true_eq] at a
    subst k
    exact h.1.output
  next a =>
    rw [decide_eq_true_eq] at a
    exact h.1.before (by omega)

theorem rawRun {p l e : Bool} (h : Has x (j-175) 47 (raw p l v e)) :
    command (frame x 16) j p (live l v ^^ e) := by
  obtain ⟨a,z⟩ := reveal p l v e
  have g := Dial.advance (b:=16) (clip h 5 (by omega)) 1 a
  rw [←Ruler.add,show 3*5+1=16 by rfl] at g
  exact g.replace (Nat.le_refl _) z

theorem normal {p l : Bool} (h : Has x (j-175) 47 (input p l v)) :
    command (frame x 16) j p (live l v) := by
  have a : Has x (j-175) 47 (raw p l v false) := by simpa [raw]
  simpa using rawRun a

theorem edit {p l : Bool} (h : Has x (j-175) 47 (input p l v)) :
    command (frame (flip x j) 16) j p (!(live l v)) := by
  have q : ∀p l v : Bool,∀i : Fin 47,
      (raw p l v true).testBit i.val=
        if i.val=39 then !(input p l v).testBit i.val else (input p l v).testBit i.val :=
    by decide +kernel
  have a : Has (flip x j) (j-175) 47 (raw p l v true) := by
    intro i r
    rw [q p l v ⟨i,r⟩,flip]
    change (if i=39 then _ else _) = _
    simp only [h _ r]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  simpa using rawRun a

theorem Okay.send (h : Okay x j (64*n) v) (l : k≤n) :
    command (frame x (fireAt k)) j (parity k) (hit k n v) ∧
    command (frame (flip (frame x (readAt k)) j) 16) j (parity k) (!(hit k n v)) := by
  rw [fireAt,Ruler.add]
  exact ⟨normal (h.ready l),edit (h.ready l)⟩

theorem Okay.trit (h : Okay x j (64*n) false) :
    Has (frame x (fireAt n)) (j-175) 16 (trit.state (key (parity n))) := by
  have z := (h.send (Nat.le_refl _)).1
  rwa [command,show hit n n false=true by simp [hit,endMark,live],active] at z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity
