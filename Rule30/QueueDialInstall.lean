import Rule30.QueueDialCrossing
import Rule30.CompassBellApertureSevenSoundPortVertical

/-!
Rewind the selected crossing to an arbitrary nonnegative date.
The clock relation below is independent of the choice of input age.
The installer uses the rank and date explicitly. Neither is supplied
to the stationary three-sample observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Crossing
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (source rewind restored)
open Latch (translate move)
open Ruler (frame)

def bank (t : Nat) := Latch.origin t 0+82
def shift (j t : Nat) := bank t-base j
def rest (j t : Nat) := translate (shift j t) (run source (time j))
def targetRow (j t : Nat) (v : Bool) := Tower.trial (rest j t) (bank t+6) v
def roof (j t : Nat) := shift j t+15+↑(time j)
def setup (j t : Nat) (v : Bool) := rewind (targetRow j t v) (roof j t) t

variable (j t : Nat) (v : Bool)

theorem stationAt (l : 580≤j) : Lower (rest j t) (bank t+82) 4 := by
  intro i
  rw [rest,translate,show bank t+82-↑i-shift j t=base j+82-↑i by unfold shift;omega]
  exact ready j l _

theorem atRest (l : 580≤j) : targetRow j t false=rest j t := by
  have q := Tower.identity (rest j t) (bank t+6)
  rw [resting (stationAt j t l)] at q
  exact q

private theorem margin : bank t+6<roof j t := by
  have a := range j
  unfold roof shift base
  omega

theorem crest : Fast.Top (targetRow j t v) (roof j t) 1 := by
  intro i
  have l := margin j t
  rw [targetRow,Tower.trial,if_neg (by omega),rest,translate,
    show roof j t+↑i-shift j t=15+↑i+↑(time j) by unfold roof;omega,←frame]
  have a : Fast.Top source 15 1 := Tower.Sentry.Canal.Edge.sourceTop.higher 14
  have h : Watched.Control.Motion.Vault.Ray.walk 1 (time j)=1 := by
    induction time j with
    | zero => rfl
    | succ u ih => rw [Watched.Control.Motion.Vault.Ray.walk,ih];rfl
  rw [a.run,h]

private theorem limit (i : Int) (h : roof j t<i) : targetRow j t v i=false := by
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=roof j t+↑k := ⟨(i-roof j t).toNat,by omega⟩
  rw [crest]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega : 1≤k) Nat.lt_two_pow_self)

theorem arrive : run (setup j t v) t=targetRow j t v := (restored (limit j t v) t).1

theorem header : Fast.Top (setup j t v) (roof j t-↑t) 1 := by
  apply Tower.Sentry.Canal.Edge.recoverTop (x:=setup j t v) (t:=t)
    ⟨roof j t-↑t,fun i hi => (restored (limit j t v) t).2 0 (by omega) i (by omega)⟩
  intro i
  have h : Watched.Control.Motion.Vault.Ray.walk 1 t=1 := by
    induction t with
    | zero => rfl
    | succ u ih => rw [Watched.Control.Motion.Vault.Ray.walk,ih];rfl
  rw [frame,arrive,show roof j t-↑t+↑i+↑t=roof j t+↑i by omega,crest,h]

theorem landing (l : 580≤j) : Lower (run (setup j t v) t) (Latch.origin t 0) 8 := by
  rw [arrive]
  have x := (stationAt j t l).west.west.west.west
  rw [show bank t+82-41-41-41-41=Latch.origin t 0 by unfold bank;omega] at x
  intro i
  rw [targetRow,Tower.trial,if_neg (by unfold bank;omega),x]

theorem westAt (l : 580≤j) : Lower (setup j t v) 0 0 := Latch.initial (landing j t v l)

theorem noEarly (l : 580≤j) (i : Nat) (h : i≤t) :
    ¬Watched.alarm.fires (run (setup j t v) i) := Latch.before (landing j t v l) i h

def sourceClock (l : 580≤j) (e : Nat) : Fast.Clock where
  x := setup j t v
  d := roof j t-↑t
  P := 2
  E := e
  B := fun r => witness 0 (roof j t-↑t) (2^(1+r))
  H := by
    intro i hi
    exact (header j t v).returns (k:=0) (P:=2) (by decide) i (by omega)
  L := by
    intro r
    have a := (westAt j t v l).changed (roof j t-↑t) (1+r)
    rw [Nat.pow_add] at a ⊢
    exact a

theorem mounted (l : 580≤j) (e : Nat) : Binary.Loaded (sourceClock j t v l e) program := by
  have q : (List.ofFn fun i : Fin (Fast.raw program).length =>
    (1:Nat).testBit i.val)=Fast.raw program := by decide +kernel
  apply Eq.trans _ q
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact header j t v i.val

private theorem commute (x : Row) (u d : Nat) :
    run (frame x d) u=frame (run x u) d := by
  funext i
  rw [frame,←run_add]
  have a := congrFun (Ruler.add x d u).symm (i-↑u)
  rw [frame,Int.sub_add_cancel,frame,show i-↑u+↑(d+u:Nat)=i+↑d by omega,Nat.add_comm d] at a
  exact a

private theorem changed (l : 580≤j) :
    Rightmost (frame (rest j t) (2*2^j)) (rest j t) (bank t+6) := by
  have a : Rightmost (frame source (2*2^j)) source (liveClock.tap j) := liveClock.change j
  have q := a.after (time j)
  rw [commute,←pin,(position j l).1] at q
  constructor
  · rw [rest,frame,move,translate,translate,
      show bank t+6+↑(2*2^j:Nat)-shift j t=base j+6+↑(2*2^j:Nat) by unfold shift;omega,
      show bank t+6-shift j t=base j+6 by unfold shift;omega]
    exact q.1
  intro i hi
  rw [rest,frame,move,translate,translate,
    show i+↑(2*2^j:Nat)-shift j t=i-shift j t+↑(2*2^j:Nat) by omega]
  exact q.2 _ (by unfold shift;omega)

private theorem localChange (l : 580≤j) :
    Rightmost (frame (targetRow j t v) (2*2^j)) (targetRow j t v) (bank t+6) := by
  have a := changed j t l
  have u : ∀i>bank t+6,targetRow j t v i=rest j t i := by
    intro i hi
    rw [targetRow,Tower.trial,if_neg (by omega)]
  cases v
  · rw [atRest j t l]
    exact a
  have g : Rightmost (targetRow j t true) (rest j t) (bank t+6) :=
    ⟨by rw [targetRow,Tower.trial,if_pos rfl,resting (stationAt j t l)]; decide,u⟩
  have y := Ruler.front g (2*2^j)
  constructor
  · rw [Bool.eq_not_of_ne y.1,Bool.eq_not_of_ne g.1]
    exact fun e => a.1 (Bool.not_inj e)
  intro i hi
  rw [y.2 i hi,u i hi,a.2 i hi]

theorem tapAt (l : 580≤j) (e : Nat) :
    (sourceClock j t v l e).tap j + ↑t=bank t+6 ∧
    run (setup j t v) t (bank t+6)=v := by
  have q : Rightmost (frame (setup j t v) (2*2^j)) (setup j t v)
      ((sourceClock j t v l e).tap j) := (sourceClock j t v l e).change j
  have a := q.after t
  rw [commute,arrive] at a
  exact ⟨a.unique (localChange j t v l),by rw [arrive,targetRow,Tower.trial,if_pos rfl]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Crossing
