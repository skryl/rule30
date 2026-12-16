import Rule30.QueueDialRange

/-!
The two prepared rows and the full support interval depend only
on the plan. An input copies one of the rows at the phase selected
by its initial Binary age. Neither subsequent command times nor
the tap geometry are looked up by the detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
open Train (input)
open Compass.Pulse (Word)
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound (Quiet)

variable (p : Plan) (xs : Word) (v : Bool)

def master := Crossing.setup (index p) (date p) v
def start := run (master p v) (2*phase p xs)
def width := (Crossing.roof (index p) (date p)).toNat
def markSite := Crossing.bank (date p)+6
def soundAt := Crossing.report (date p)-2*phase p xs

private def data (p : Plan) (w : Word) :=
  List.ofFn fun i : Fin (width p) =>
    start p (Train.unpack w) (w.getLast?.getD false) (1+↑i.val)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data := data p

def ref := Crossing.sourceClock (index p) (date p) v (high p) 0

variable (f : Fits p xs)

def clock (f : Fits p xs) :=
  Shift.clock (ref p v) (phase p xs) (power p xs) (multiple p xs) (scaleOdd p xs f)
    (Binary.age 0 (input xs v))

include f

theorem west : Lower (start p xs v) 0 0 := by
  have e := within p xs f
  have q : Quiet (master p v) (2*phase p xs) := by
    intro i l
    exact Crossing.noEarly _ _ _ (high p) i (by omega)
  exact (q.lower (Crossing.westAt _ _ _ (high p))).phase (aligned p xs)

theorem east (i : Int) (l : ↑(width p)<i) : start p xs v i=false := by
  let r := Crossing.roof (index p) (date p)-↑(date p)
  let t := 2*phase p xs
  have g := within p xs f
  have a : r+↑t<i := by unfold width at l;unfold r t;omega
  obtain ⟨j,e⟩ : ∃ j:Nat,i=r+↑j+↑t := ⟨(i-r-↑t).toNat,by omega⟩
  have b := (Crossing.header (index p) (date p) v).run t j
  have c : Watched.Control.Motion.Vault.Ray.walk 1 t=1 := by
    induction t with
    | zero => rfl
    | succ k ih => rw [Watched.Control.Motion.Vault.Ray.walk,ih];rfl
  rw [c,Nat.testBit_lt_two_pow
    (Nat.lt_of_le_of_lt (by omega : 1≤j) Nat.lt_two_pow_self)] at b
  rw [e]
  exact b

theorem placed : (encoding p).row (input xs v)=start p xs v := by
  have g : ((input xs v).getLast?.getD false)=v := by cases v <;> simp [input,Train.last]
  funext i
  rw [Encoding.row]
  dsimp only [encoding,data]
  simp only [Train.recover,g]
  split
  · rename_i a
    rw [wall_read]
    have q := west p xs v f (1-i-1).toNat
    rw [show 0-↑(1-i-1).toNat=i by omega] at q
    exact q.symm
  split
  · simp only [Train.recover,g,List.get_eq_getElem,List.getElem_ofFn,show 1+↑(i-1).toNat=i by omega]
  rename_i a
  rw [List.length_ofFn] at a
  rw [east p xs v f _ (by omega)]
  simp [Period.read]

theorem loaded : Binary.Loaded (clock p xs v f) program :=
  Shift.loaded _ _ _ _ _ _ (Crossing.mounted _ _ _ _ _)

theorem address :
    (clock p xs v f).tap (Train.rank xs)+↑(wait p xs)=markSite p := by
  have a : (ref p v).tap (index p)+↑(date p)=markSite p :=
    (Crossing.tapAt _ _ _ (high p) 0).1
  have b := fitsTime p xs f
  rw [clock,Shift.tap,rankEq p xs f,show (ref p v).P=2 by rfl]
  omega

theorem meeting : run (start p xs v) (wait p xs)=Crossing.targetRow (index p) (date p) v := by
  rw [start,←run_add,fitsTime p xs f,master,Crossing.arrive]

theorem bit : run (start p xs v) (wait p xs) (markSite p)=v := by
  rw [meeting p xs v f,Crossing.targetRow,markSite,Tower.trial,if_pos rfl]

theorem restore (w : Bool) :
    Tower.trial (run (start p xs v) (wait p xs)) (markSite p) w =
      run (start p xs w) (wait p xs) := by
  rw [meeting p xs v f,meeting p xs w f]
  funext i
  by_cases e : i=Crossing.bank (date p)+6 <;> simp [Tower.trial,Crossing.targetRow,markSite,e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
