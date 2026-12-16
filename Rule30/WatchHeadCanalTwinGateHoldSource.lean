import Rule30.WatchHeadCanalTwinGateHoldIncoming

/-! Every positive run generates a request at site 6.
On the continuing run every assignment already holds, forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
open Meter.Thirteen
open Two (Data)
open Line (ports)
open Rail (visit)
set_option Elab.async false

def incomingIndex (n : Nat) := 19+13*n
def firstLap (p : Data) (n : Nat) := 263+129*n+(ports p).1.toNat
def request (p : Data) (n : Nat) := visit (incomingIndex n) (ports p).1

variable {x e : Row} {p : Data} {f : Schedule} {t n : Nat}

theorem position (n : Nat) : Rail.station n (incomingIndex n)=41 := by
  unfold Rail.station Rail.west incomingIndex;omega

theorem time (p : Data) (n : Nat) : request p n+116=13*firstLap p n := by
  unfold request visit incomingIndex firstLap;omega

theorem west (p : Data) (e : Row) (n : Nat) : Lower (Rail.row p e n) 41 10 := by
  have z := Line.reach (Rail.low p e n) (incomingIndex n)
  change Lower _ (Rail.station n (incomingIndex n)) _ at z
  rw [position] at z
  exact z.phase (by unfold incomingIndex;omega)

theorem intact (e : Row) (n : Nat) (a : (ports p).2=true) (i : Nat) (l : i<request p n) :
    Lower (run (Rail.row p e n) i) 41 (10+i) := by
  obtain ⟨q,s⟩ := Rail.active e n a
  have r := (deliver q s.pulse (incomingIndex n)).1.2
  rw [show Rail.west n-41*↑(incomingIndex n)=41 from position n,
    show Rail.launch p+129*incomingIndex n=request p n by unfold Rail.launch request visit;omega] at r
  induction i with
  | zero => exact west p e n
  | succ j ih => exact (ih (by omega)).next (r j (by omega))

theorem arrivalAt (e : Row) (n : Nat) (f : Schedule) (a : (ports p).2=true) :
    let x := Rail.row p e n
    (∀i≤13*firstLap p n,path x f i=run x i) ∧ Pending (path x f) (firstLap p n) := by
  have q := Rail.reaches e n (incomingIndex n) a
  rw [position] at q
  exact incoming f _ _ (time p n) q (intact e n a)

def Silent (y : Nat → Row) := ∀i,Waiting (y i) i ∧ ¬Cycle.alarm y i

theorem silent {y : Nat → Row} (h : ∀i,Waiting (y i) i) : Silent y :=
  fun i => ⟨h i,Cycle.dormant (fun j _ => (h j).1 3)⟩

theorem idle (e : Row) (n : Nat) (f : Schedule) (a : (ports p).2=false) :
    let x := Rail.row p e n
    path x f=run x ∧ Silent (path x f) := by
  have v (i : Nat) : Lower (run (Rail.row p e n) i) 41 (10+i) := by
    have z := Rail.resting e n (incomingIndex n) a i
    rw [position] at z
    exact z.phase (by unfold incomingIndex;omega)
  have g : path (Rail.row p e n) f=run (Rail.row p e n) :=
    funext fun i => unchanged f (fun j _ => (ahead (v j)).1)
  exact ⟨g,by rw [g];exact silent (fun i => (ahead (v i)).2)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
