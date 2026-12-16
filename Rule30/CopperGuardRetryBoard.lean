import Rule30.CopperGuardRetryCrossing

/-!
Every opportunity uses the same two candidate inputs. The strobe,
cut, displacement and nominal command date depend on the requested
number of missed packets alone. The effective initial row uses the
initial tape only in its Binary age.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

def socket (n : Nat) : Socket :=
  ⟨program,count n,age (count n) (Siren.flag++payload n)-age 0 (input false),0⟩
def clock (n : Nat) := (socket n).clock
def bias (n : Nat) := phase (clock n) (count n)
def entry (n : Nat) (w : Word) := bias n+age 0 w
def original (n : Nat) (w : Word) := (clock n).row (entry n w)
def seed (n : Nat) (w : Word) :=
  let q := socket n
  Copper.plug (original n w) q.ray q.tick
def panel (n : Nat) (w : Word) :=
  Coupler.Panel (run (seed n w) (socket n).tick) (socket n).port

variable (n : Nat) (w : Word)

theorem fixedPeriod : (socket n).period=2^18 := by
  have a : (3:Nat)≤Nat.log2 14 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 14<4 := (Nat.log2_lt (by decide)).mpr (by decide)
  have g : (socket n).halves=14 := by
    change ((Queue.Fast.raw program).length+1)/2=14
    decide
  rw [Socket.period,Socket.power,g,show Nat.log2 14=3 by omega]

theorem above (i : Int) (h : (socket n).ray≤i) : seed n w i=original n w i :=
  Copper.upper _ _ _ _ _ h

theorem fit : panel n w := (Copper.fit _ _ _).1

theorem below : Canal.Lower (seed n w) (socket n).west 4 :=
  Copper.rewound (show Coupler.Panel _ _ from fit n w).1

theorem header (i : Int) (h : 0≤i) : seed n w i=(socket n).base i := by
  rw [above _ _ _ (Int.le_trans (socket n).east h)]
  exact (clock n).fixed _ _ h

theorem stable (i : Int) (h : 0≤i) :
    frame (seed n w) (socket n).period i=seed n w i := by
  rw [Ruler.same (header n w) _ _ h,(socket n).returns _ h,header _ _ _ h]

def sender : Clock where
  x := seed n w
  d := 0
  P := (socket n).period
  E := age 0 w
  B j := Copper.locate (seed n w) 0 (socket n).west ((socket n).period*2^j)
  H := stable n w
  L j := Copper.found (below n w)
    (by have := (socket n).east;unfold Socket.west Socket.port Copper.port;omega)
    ((socket n).dyad j)

theorem loaded : Queue.Binary.Loaded (sender n w) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change seed n w (0+↑i)=_
  rw [header _ _ _ (by omega),Socket.base,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  change ((Queue.Fast.raw program)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem tap (i : Nat) (l : i≤count n+1) :
    (sender n w).tap i=(clock n).tap i := by
  have h := (clock n).front (entry n w) i
  rw [(clock n).add] at h
  apply ((sender n w).change _).unique
  apply GuardMeet.transfer h
  intro j a
  apply above
  change (clock n).tap (count n+1)≤j
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Int.le_of_lt a
  exact Int.le_of_lt (Int.lt_trans ((clock n).decreasing u) a)

theorem view (j t : Nat) (l : j≤count n+1) :
    (sender n w).row t ((sender n w).tap j)=
      (clock n).row (entry n w+t) ((clock n).tap j) := by
  rw [tap _ _ _ l,(clock n).add]
  apply Ruler.same (above n w)
  change (clock n).tap (count n+1)≤(clock n).tap j
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Int.le_refl _
  exact Int.le_of_lt ((clock n).decreasing u)

end Rule30.Copper.GuardRetry
