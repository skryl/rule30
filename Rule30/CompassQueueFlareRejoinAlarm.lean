import Rule30.CompassQueueFlareRejoinPath

/-! Two real writes per history, a single-cell exchange of entire
arrival rows, and the exact continuous-time diagnostic response.
The histories use different elapsed times and initial inverse strips. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open CTS (initial next)
open Prefix (alarm)
open Focus.Path (state elapsed)
open Fast (fetchRaw shape)

def writer (b : Bool) := if b then 0 else 1
def firstTail (b : Bool) := if b then [false,true] else [true]

variable (m : Nat) (b : Bool)

def Writes (i : Nat) (u : Word) (d : Bool) :=
  let q := reader m b
  let n := elapsed program (input b) i
  let x := q.row n
  q.parse x (3*i) (true::u)=true ∧
  fetchRaw [1,1,1,0] (q.table 3 x) (3*i)=[d] ∧
  (∀ t,q.RawMove [1,1,1,0] x t ↔ t=skip (3*i) true+2^(limit (3*i+3) u)*Queue.body [d]) ∧
  (state program (input b) (i+1)).tape=u++[d]

theorem writeAt (i : Nat) (u : Word) (d : Bool) (e : i<3)
    (a : (state program (input b) i).tape=true::u)
    (f : production program (3*i) true=[d])
    (v : (state program (input b) (i+1)).tape=u++[d]) :
    Writes m b i u d := by
  let q := reader m b
  have j : q.Loaded program := loaded ..
  have l := (frontEnd (input b) (by cases b <;> decide)).1
  have k := (Focus.Path.reaches (p:=program) (w:=input b) (k:=i)
    (fun z h => l z (by omega))).2
  rw [a] at k
  refine ⟨(q.parsed k ..).mpr ⟨rfl,rfl⟩,?_,?_,v⟩
  · change fetchRaw (shape program) (q.table (shape program).sum _) _=_
    rw [q.rawRead j,Fast.fetched]
    exact f
  intro t
  rw [←f]
  exact q.rawMove j k t

theorem writes :
    Writes m b (writer b) (firstTail b) b ∧ Writes m b 2 [b] false ∧
      (state program (input b) 3).tape=generated b := by
  refine ⟨writeAt _ _ _ _ _ ?_ ?_ ?_ ?_,writeAt _ _ _ _ _ ?_ ?_ ?_ ?_,?_⟩ <;> cases b <;> decide

def hereAt := Key.tap (26061+m)
def flight := 677641+26*m

theorem physical :
    (reader m b).tap 10+↑(ticks (input b))=hereAt m := by
  rw [reader,tap,pos,pin,place,Int.sub_add_cancel]
  rfl

theorem arrived : run ((code m).row (input b)) (ticks (input b))=contact m b := by
  rw [fromWord]
  rfl

theorem change : Copy.flip (contact m b) (hereAt m)=contact m (!b) := by
  cases b
  · exact pair m
  change Copy.flip (contact m true) _=contact m false
  rw [←pair]
  funext i
  unfold Copy.flip hereAt
  split <;> simp_all

theorem applied (a : Bool) :
    (reader m a).Mark 4 3 (view m a b) ↔ alarm.eventually (contact m b) := by
  have p := opening (input b) m
  rw [place] at p
  rw [sees,Prefix.hears,contact,Key.atRest p,←place m b]
  exact (iff_of_eq ((congrArg (fun x => x=true) ((data (input b) m).trans (live b))).symm))

theorem answer : alarm.eventually ((code m).row (input b)) ↔ b=true := by
  rw [response,marked,written]
  exact ⟨Option.some.inj,congrArg some⟩

theorem source : Halts next target.marked (initial program (input b)) ↔ b=true :=
  (correct (input b) 0 (by cases b <;> decide)).trans (answer 0 b)

theorem originalFirst : first ((code m).row (input true)) (716731+26*m) := by
  have z := positive (input true) m (live true)
  rw [time,place,if_pos rfl,
    show 39090+3+26*(26061+m+2)=716731+26*m by omega] at z
  rw [fromWord]
  exact z

theorem switchedFirst : first (contact m true) (flight m) := by
  have p := opening (input true) m
  rw [place] at p
  have f := data (input true) m
  rw [pin,place,live] at f
  rw [flight,show 677641+26*m=3+26*(26061+m+2) by omega]
  exact Key.posted p f

theorem negative : ∀ t,¬alarm.fires (run ((code m).row (input false)) t) :=
  fun t h => Bool.false_ne_true ((answer m false).mp ⟨t,h⟩)

theorem veto : ∀ t,¬alarm.fires (run (Copy.flip (contact m true) (hereAt m)) t) := by
  rw [change]
  exact fun t h => Bool.false_ne_true (((sees m false false).mp
    ((applied m false false).mpr ⟨t,h⟩)))

theorem release : first (Copy.flip (contact m false) (hereAt m)) (flight m) := by
  rw [change]
  exact switchedFirst m

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
