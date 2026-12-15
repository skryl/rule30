import Rule30.CompassQueueFlareDispatch
import Rule30.CompassQueueFlareHeartbeat

/-! An elevenfold strobe on the same row. A common deadline,
upper calibration, key and flight path serve two initial ages.
Only the initial age changes between the two installations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Fast (Clock)
open Pulse (Word)
open CTS (Program)

def slow (c : Clock) (u : Nat) : Clock where
  x := c.x
  d := c.d
  E := u
  P := c.P*11
  B := c.distance
  H := c.fixed 11
  L j := by
    have h := (Binary.Synchrony.moved c 0 5 0 j).1
    rw [Nat.zero_add,c.zero] at h
    rw [Nat.mul_assoc]
    exact h

theorem slowRow (c : Clock) (u v : Nat) : (slow c u).row v=c.row (11*v) := by
  rw [Clock.row,Clock.row]
  exact congrArg (Ruler.frame _) (Nat.mul_assoc ..)

theorem slowTap (c : Clock) (u j : Nat) : (slow c u).tap j=c.tap j := by
  apply Rightmost.unique ((slow c u).change j)
  rw [slowRow]
  have h := Binary.Synchrony.moved c 0 5 0 j
  rw [Nat.zero_add,c.zero] at h
  exact h

variable (q : Clock) (k j e s u : Nat)

def source := Focus.age (turn q k j) (lead j (e+11*s)+u)
def board := Focus.board (source q k j e s u) (11*s) j
def contact := q.P*(11*s)
def pin := Key.tap (Focus.station (contact q s))

variable {d : Nat}

def reader (h : q.P=2^d) :=
  slow (Focus.clock (source q k j e s u) (11*s) j d h) u

theorem actual (h : q.P=2^d) : (reader q k j e s u h).x=board q k j e s u := rfl
theorem period (h : q.P=2^d) : (reader q k j e s u h).P=q.P*11 := rfl
theorem initial (h : q.P=2^d) : (reader q k j e s u h).E=u := rfl

theorem onBeat (h : q.P=2^d) (n : Nat) : 11∣(reader q k j e s u h).P*n := by
  rw [period]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

theorem loaded (h : q.P=2^d) {p : Program} (g : Binary.Loaded q p) :
    Binary.Loaded (reader q k j e s u h) p := by
  let c := source q k j e s u
  have b : Binary.Loaded c p := by
    apply Eq.trans _ g
    unfold Binary.table
    congr 1
    funext i
    change (turn q k j).row _ (q.d+↑i.val)=q.x _
    rw [Clock.fixed _ _ _ (by change q.d ≤ _;omega)]
    exact q.fixed _ _ (by omega)
  apply Eq.trans _ b
  unfold Binary.table
  congr 1
  funext i
  change Focus.board c (11*s) j (Focus.edge c (11*s) j+↑i.val)=c.x (c.d+↑i.val)
  have a := (Focus.order c (11*s) j).2
  rw [Focus.before _ _ _ _ (by omega)]
  congr 1
  unfold Focus.edge
  omega

theorem address (h : q.P=2^d) :
    (reader q k j e s u h).tap (j+1)+↑((reader q k j e s u h).P*s)=pin q s := by
  rw [period,Nat.mul_assoc,reader,slowTap,Focus.selected,Focus.pos,show (source q k j e s u).P=q.P from rfl,
    Int.sub_add_cancel]
  rfl

theorem arrival (w : k≤j+1) :
    Key.Open (run (board q k j e s u) (contact q s)) (Focus.station (contact q s)) true := by
  have b := Focus.opening (source q k j e s u) (11*s) j
  rw [source,Focus.polarity,polarity q k j w] at b
  exact b

theorem unique (t : Nat) : Key.event (run (board q k j e s u) t) ↔ t=contact q s :=
  Focus.unique ..

theorem level :
    run (board q k j e s u) (contact q s) (pin q s)=
      (turn q k j).row (lead j (e+11*s)+u+11*s) ((turn q k j).tap (j+1)) := by
  have b := Focus.input (source q k j e s u) (11*s) j
  rw [source,Focus.aged,Focus.location] at b
  exact b

theorem hot (w : k≤j+1) : run (board q k j e s e) (contact q s) (pin q s)=true := by
  rw [level,Nat.add_assoc]
  exact high q k j w _

theorem cold (w : k≤j+1) :
    run (board q k j e s (e+2^k)) (contact q s) (pin q s)=false := by
  rw [level,show lead j (e+11*s)+(e+2^k)+11*s=lead j (e+11*s)+(e+11*s)+2^k by omega]
  exact low q k j w _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
