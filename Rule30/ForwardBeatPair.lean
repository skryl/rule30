import Rule30.ForwardBeatSplit

/-!
At contact the pair has ceased to be 01. Four rear units later,
the next contact in the master row lies at least two rays lower.
The same pair, moving right at unit speed, is therefore 01.
This local transition needs no side or parity correction.
-/
namespace Rule30.ForwardBeat
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data budget)
open CTS (Program)
open ForwardPulse (rail pair)
open ForwardDelay (view)
open ForwardEdge (At Port index face_at film)
open ForwardBounce (Desk AtLevel)
open ForwardLocal (now lag)
open ForwardDuet (distance)

def raw (a : Desk) (u : Nat) :=
  (frame a.scene u (-1), frame a.scene u 0)

def see (d : Nat) (a : Desk) (t : Nat) := raw a (t-now d a)

def clear : Bool × Bool := (false,true)

variable {p : Program} {O n j T : Nat} {z : Port}

theorem struck (f : At p O z j T) : raw z.pose 0≠clear := by
  have c := (ForwardDuet.gap f.aligned).contact (ForwardDuet.live f.aligned)
  have q := pair ((panel p).stream T) (-2) (lag (index p z j))
  rw [raw,Ruler.origin,f.scene,f.delay,q.1,q.2,clear]
  have k := c.2
  simp only [index,film,f.date] at k
  split at k
  · exact fun h => Bool.noConfusion (k.symm.trans (Prod.mk.inj h).2)
  exact fun h => Bool.noConfusion (k.1.symm.trans (Prod.mk.inj h).1)

theorem openPair (p : Program) (h : AtLevel T j) (m : Nat)
    (e : m<(-2-(panel p).tap j).toNat/2) :
    view ((panel p).stream T) m (rail (-2) m) (-1)=false ∧
    view ((panel p).stream T) m (rail (-2) m) 0=true := by
  have f := (face_at (p:=p) (Nat.zero_add T) h).aligned
  have c := ((ForwardDuet.gap f).contact (ForwardDuet.live f)).1 m e
  have q := pair ((panel p).stream T) (-2) m
  rw [q.1,q.2]
  simpa [index,film,ForwardEdge.face] using c

theorem nextPair (f : At p O z (n+2) (140*2^n)) :
    raw z.pose (4*budget (data p).length (2^n))=clear := by
  have u : AtLevel (140*2^n+4*2^n) (n+4) := by
    refine ⟨4,?_⟩
    rw [Nat.pow_add,show 2^4=16 from rfl]
    omega
  have a := (panel p).decreasing (show n+3<n+4 by omega)
  have b := (panel p).decreasing (show n+2<n+3 by omega)
  have l : z.pose.lag<(-2-(panel p).tap (n+4)).toNat/2 := by
    rw [f.delay,lag,distance,index]
    have t := f.aligned.high.1
    simp only [index] at t
    dsimp only
    omega
  have e := openPair p u _ l
  rw [raw,f.scene,ForwardDelay.along,←ForwardLocal.rate,Nat.add_comm z.pose.lag]
  have k : frame ((panel p).stream (140*2^n)) (budget (data p).length (4*2^n))=
      (panel p).stream (140*2^n+4*2^n) := (panel p).clock ..
  unfold view at *
  rw [Ruler.add,k,e.1,e.2]
  rfl

end Rule30.ForwardBeat
