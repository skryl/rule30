import Rule30.DoubleRelayBobbinTrackPostStrip
import Rule30.DoubleRelayBobbinTrackPostWindow

/-! Find the moving tap from the stationary column at 164. For a
prefix of n samples the sentinel n means that its bit has not yet
arrived. The reconstruction uses only the literal eastern header. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream init)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop} {x y : Row} {s : Nat → Bool} {n : Nat}

/-- Index of the first nonzero moving-frame difference, measured
west from the receipt site. The bound n is excluded. -/
def scan (x : Row) (p n : Nat) :=
  Odometer.first (fun i=>decide (Ruler.frame x p (164-↑i)≠x (164-↑i))) n

theorem scan_exact {p r : Nat} (m : Rightmost (Ruler.frame x p) x (164-↑r))
    (e : ∀j : Int,164-↑n<j → x j=y j) : scan y p n=min r n := by
  let f := fun i : Nat=>decide (Ruler.frame y p (164-↑i)≠y (164-↑i))
  let u := scan y p n
  have a : u≤n ∧ (∀i<u,f i=false) ∧ (f u=false → u=n) := Odometer.first_spec f n
  have b (i : Nat) (l : i<n) : f i=false ↔ Ruler.frame x p (164-↑i)=x (164-↑i) := by
    have h : ∀j≥(164:Int)-↑i,x j=y j := fun _ _=>e _ (by omega)
    rw [h _ (Int.le_refl _),Ruler.same h p _ (Int.le_refl _)]
    simp [f]
  change u=min r n
  by_cases l : u<min r n
  · have g := a.2.2 ((b u (by omega)).mpr (m.2 _ (by omega)))
    omega
  by_cases l' : r<u
  · apply False.elim
    exact m.1 ((b r (by omega)).mp (a.2.1 r l'))
  omega

def east (P w : Word) : Row := fun j=>TrackUniform.row P w (j-38)
def chart (P w : Word) (s : Nat → Bool) (n : Nat) := strip (east P w) 164 s n
def sizeAt (P w : Word) (i : Nat) := (TrackUniform.gate P w).P * 2^(3*i+1)
def probe (P w : Word) (s : Nat → Bool) (n i : Nat) :=
  scan (chart P w s n) (sizeAt P w i) n

variable (h : Latch.Emitter P w H)

def horizon (i : Nat) := 126+(clock h).distance (3*i+1)

theorem tap (i : Nat) : (clock h).tap (3*i+1)=164-↑(horizon h i) := by
  rw [Clock.tap,horizon,show (clock h).d=38 from rfl];omega

theorem extent (i : Nat) : 127+3*i≤horizon h i := by
  have a := depth (clock h) (3*i+1)
  rw [tap,show (clock h).d=38 from rfl] at a;omega

theorem grows {i j : Nat} (l : i<j) : horizon h i<horizon h j := by
  have a := (clock h).decreasing (show 3*i+1<3*j+1 by omega)
  rw [tap,tap] at a
  omega

def Samples (n : Nat) (s : Nat → Bool) := ∀i<n,s i=trace (row h) 164 i

theorem captured (a : Samples h n s) :
    ∀j : Int,164-↑n<j → chart P w s n j=row h j :=
  recovery (fun j l=>literal h j (by omega)) a

theorem locate (a : Samples h n s) (i : Nat) :
    probe P w s n i=min (horizon h i) n := by
  have m := (clock h).change (3*i+1)
  rw [tap] at m
  exact scan_exact (x:=row h) (y:=chart P w s n) (p:=sizeAt P w i) m
    (fun j l=>(captured h a j l).symm)

theorem located (a : Samples h n s) (i : Nat) :
    probe P w s n i<n ↔ horizon h i<n := by rw [locate h a];omega

theorem punctual (i : Nat) :
    horizon h i+20002≤tick (clock h) P w i := by
  have l := (interval (clock h) h i).1
  have u : 2147483648≤group (clock h) i :=
    Nat.le_trans (TrackChime.Cycle.large ..) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have f := gap_le (clock h) i
  unfold gap at f
  unfold horizon
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
