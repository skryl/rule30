import Rule30.DoubleRelayBobbinTrackLatchDuoEastPair

/-! Two canonical earlier fronts, replayed on an unedited literal row.
The same appointment works for either payload. At the remote column the
first high occurs exactly four rank periods later on a low head. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (P v : Word)

def lag (i : Nat) := 4*stepSize P v i+2
def width (i d : Nat) := 2*lag P v i+2*d+2
def launch (i d n : Nat) := instant P v i (width P v i d) n
def anchor (i d n : Nat) : Int := ↑(launch P v i d n)-↑(lag P v i)
def post (i d n : Nat) : Int := anchor P v i d n-↑d
def eta (i d : Nat) := d+(if samples P v true i then 0 else 4*stepSize P v i)

def early (i : Nat) := (gate P v).P*active i (samples P v true i)+1

theorem root : TrackOrigin.Root (row P v) := by
  rw [row,TrackOrigin.literalRow]
  exact TrackOrigin.ready ..

theorem phase (i : Nat) :
    early P v i=if samples P v true i then 2*stepSize P v i+1 else 1 := by
  unfold early active stepSize
  cases samples P v true i
  · simp
  simp only [Bool.toNat_true,Nat.mul_one,if_true,Nat.pow_succ]
  ac_rfl

theorem meet (i d : Nat) :
    2*early P v i+eta P v i d=lag P v i+d := by
  rw [phase,lag,eta]
  split <;> omega

theorem distance (i d : Nat) : d≤eta P v i d ∧ eta P v i d≤d+4*stepSize P v i := by
  rw [eta];split <;> omega

theorem earlier (i : Nat) : 1≤early P v i := by rw [phase];split <;> omega

theorem border (i d n : Nat) :
    point P v i (width P v i d) n - ↑(width P v i d) ≤
      post P v i d n-↑(eta P v i d+2:Nat) := by
  have := distance P v i d
  have := radius P v i
  unfold post anchor launch instant point
  rw [site,tap]
  unfold width lag
  omega

variable {P v} {H : Prop}
theorem scene (h : Emitter P v H) (i w n j : Nat) {a : Int}
    (l : point P v i w n-↑w ≤ a-↑j) :
    run (row P v) (instant P v i w n+j) a =
      run (row P v) (early P v i+j) (a-↑(instant P v i w n)+↑(early P v i)) := by
  rw [run_add,run_add,show a-↑(instant P v i w n)+↑(early P v i) =
    a+(↑(early P v i)-↑(instant P v i w n)) by omega]
  have y := light_cone (x:=run (row P v) (instant P v i w n))
    (y:=fun b => run (row P v) (early P v i) (b+(↑(early P v i)-↑(instant P v i w n))))
    (i:=a) (t:=j) (by
      intro b r _
      rw [profile h i w n (by omega),row,TrackOrigin.literalRow,
        (gate P v).fromSeed,Ruler.frame]
      change run (gate P v).e.seed (early P v i) (b-↑(instant P v i w n)+↑(early P v i))=_
      rw [show b-↑(instant P v i w n)+↑(early P v i)=
        b+(↑(early P v i)-↑(instant P v i w n)) by omega]
      rfl)
  rw [TrackOrigin.shifted] at y
  exact y

theorem remote (h : Emitter P v H) (i d n : Nat) {j : Nat}
    (l : j≤eta P v i d+2) :
    run (row P v) (launch P v i d n+j) (post P v i d n)=
      run (row P v) (early P v i+j) (0-↑(early P v i+eta P v i d:Nat)) := by
  have b := border P v i d n
  rw [launch,scene h (l:=by omega)]
  have := meet P v i d
  congr 1
  rw [post,anchor,launch]
  omega

theorem first (h : Emitter P v H) (i d n : Nat) :
    (∀j, j<eta P v i d →
      run (row P v) (launch P v i d n+j) (post P v i d n)=false) ∧
    run (row P v) (launch P v i d n+eta P v i d) (post P v i d n)=true := by
  constructor
  · intro j l
    rw [remote h i d n (by omega)]
    exact ((root P v).1.after _).2 _ (by omega)
  rw [remote h i d n (by omega)]
  exact ((root P v).1.after _).1

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
