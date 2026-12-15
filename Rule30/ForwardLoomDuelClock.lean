import Rule30.ForwardLoomDuelBoard

/-! The sampled cell is exactly a moving Queue tap. No register
input is supplied in addition to the moving row. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable (j l : Nat) (t : Nat) (q : Clock) (k : Nat)

def origin := pin j-↑t
def shift := q.tap k-origin j t
def feed : Row := fun i => q.x (i+shift j t q k)
def panel (j l : Nat) (t : Nat) (q : Clock) (k : Nat) := board j l (feed j t q k) t
def edge := q.d-shift j t q k

theorem limits : site0 l t≤origin j t ∧ origin j t≤edge j t q k := by
  constructor
  · dsimp [site0,origin,pin,Switch.Probe.contact,Toggle.atSite,site,due,number];omega
  unfold edge shift Clock.tap
  omega

theorem nativeRay (u : Nat) (i : Int) :
    run (feed j t q k) u i=run q.x u (i+shift j t q k) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem frameRay (u : Nat) (i : Int) (h : origin j t≤i) :
    frame (panel j l t q k) u i=frame q.x u (i+shift j t q k) := by
  rw [frame,panel,kept _ _ _ _ _ _ (by unfold origin at h;omega),nativeRay,frame]
  congr 1
  omega

theorem initial (i : Int) (h : origin j t≤i) : panel j l t q k i=q.x (i+shift j t q k) := by
  simpa only [Ruler.origin] using frameRay j l t q k 0 i h

variable {r : Nat} (p : q.P=2^r)

def clock (p : q.P=2^r) : Clock where
  x := panel j l t q k
  d := edge j t q k
  P := q.P
  E := q.E
  H := by
    intro i hi
    have g := (limits j l t q k).2
    rw [frameRay _ _ _ _ _ _ _ (by omega),initial _ _ _ _ _ _ (by omega),
      q.H _ (by unfold edge at hi;omega)]
  B u := (edge j t q k-inspect (site0 l t-77) (2^(r+u))).toNat
  L u := by
    obtain ⟨a,c⟩ := limits j l t q k
    have g := interior (site0 l t-77) (2^(r+u))
    rw [p,←Nat.pow_add,
      show edge j t q k-↑(edge j t q k-inspect (site0 l t-77) (2^(r+u))).toNat=
        inspect (site0 l t-77) (2^(r+u)) by omega]
    exact (wall j l (feed j t q k) t).changed _

theorem selected : (clock j l t q k p).tap k=origin j t := by
  apply Rightmost.unique ((clock j l t q k p).change k)
  have a := q.change k
  change Rightmost (frame (panel j l t q k) (q.P*2^k)) (panel j l t q k) (origin j t)
  constructor
  · rw [frameRay _ _ _ _ _ _ _ (by omega),initial _ _ _ _ _ _ (by omega),
      show origin j t+shift j t q k=q.tap k by unfold shift;omega]
    exact a.1
  intro i hi
  rw [frameRay _ _ _ _ _ _ _ (by omega),initial _ _ _ _ _ _ (by omega)]
  exact a.2 _ (by unfold shift;omega)

theorem tableFixed (n : Nat) : (clock j l t q k p).table n (panel j l t q k)=q.table n q.x := by
  unfold Clock.table
  congr 1
  funext i
  change frame (panel j l t q k) (q.P-1) (edge j t q k+1+↑i.val)=_
  have g := (limits j l t q k).2
  rw [frameRay _ _ _ _ _ _ _ (by omega)]
  congr 1
  unfold edge
  omega

open Focus (age)
variable (e n : Nat)

def line (j l : Nat) (q : Clock) (e n k : Nat) := panel j l (q.P*n) (age q e) k

theorem view (i : Int) : run (feed j (q.P*n) (age q e) k) (q.P*n) i=
    q.row (e+n) (q.tap k+(i-pin j)) := by
  rw [nativeRay,←Focus.aged,Clock.row,Ruler.frame,shift,Focus.location]
  change run (age q e).x (q.P*n) (i+(q.tap k-origin j (q.P*n)))=
    run (age q e).x (q.P*n) (q.tap k+(i-pin j)+↑(q.P*n:Nat))
  congr 1
  unfold origin
  omega

end Rule30.ForwardLoom.Duel
