import Rule30.CopperGuardBatchTune
import Rule30.CopperFuseCarrier
/-!
One clock and one station for every slot j≤s and both branches.
Only the ordinary Binary input age enters the row constructor.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

def clock (s n : Nat) := (Socket.mk program (rank s n) 0 0).clock
def mult (s n : Nat) := tune (clock s n) s n s
def loadAge (s n : Nat) := age (rank s n) (Siren.render (Siren.train (volume s n)))
def target (s n : Nat) := loadAge s n-origin s n s
def socket (s n : Nat) : Socket :=
  ⟨program,rank s n,mult s n*target s n,0⟩
def stride (s n : Nat) := (socket s n).period*mult s n
def entry (s n : Nat) (w : Word) :=
  bias (clock s n) (rank s n)+mult s n*age 0 w
def original (s n : Nat) (w : Word) := (clock s n).row (entry s n w)
def seed (s n : Nat) (w : Word) :=
  let q := socket s n
  Copper.plug (original s n w) q.ray q.tick
def panel (s n : Nat) (w : Word) :=
  Coupler.Panel (run (seed s n w) (socket s n).tick) (socket s n).port

variable (s n : Nat) (w : Word)

theorem calibrated (j : Nat) (h : j≤s) :
    phase (clock s n) s n j (mult s n)=true :=
  (tuned (clock s n) s n s (Nat.le_refl _)).2 j (by omega) h

theorem residue : mult s n%4=1 :=
  (tuned (clock s n) s n s (Nat.le_refl _)).1

theorem odd : mult s n%2=1 := by have := residue s n;omega

theorem fixedPeriod : (socket s n).period=2^25 := by
  have a : (4:Nat)≤Nat.log2 20 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 20<5 := (Nat.log2_lt (by decide)).mpr (by decide)
  have g : (socket s n).halves=20 := by
    change ((Queue.Fast.raw program).length+1)/2=20
    decide
  rw [Socket.period,Socket.power,g,show Nat.log2 20=4 by omega]

theorem positive : 0<stride s n :=
  Nat.mul_pos (Nat.two_pow_pos _) (by have := odd s n;omega)

theorem date : (socket s n).tick=stride s n*target s n :=
  (Nat.mul_assoc _ _ _).symm

theorem above (i : Int) (h : (socket s n).ray≤i) :
    seed s n w i=original s n w i := Copper.upper _ _ _ _ _ h

theorem fit : panel s n w := (Copper.fit _ _ _).1

theorem below : Canal.Lower (seed s n w) (socket s n).west 4 :=
  Copper.rewound (show Coupler.Panel _ _ from fit s n w).1

theorem header (i : Int) (h : 0≤i) : seed s n w i=(socket s n).base i := by
  rw [above _ _ _ _ (Int.le_trans (socket s n).east h)]
  exact (clock s n).fixed _ _ h

theorem stable (i : Int) (h : 0≤i) :
    frame (seed s n w) (socket s n).period i=seed s n w i := by
  rw [Ruler.same (header s n w) _ _ h,(socket s n).returns _ h,header _ _ _ _ h]

def unit : Clock where
  x := seed s n w
  d := 0
  P := (socket s n).period
  E := age 0 w
  B j := Copper.locate (seed s n w) 0 (socket s n).west ((socket s n).period*2^j)
  H := stable s n w
  L j := Copper.found (below s n w)
    (by have := (socket s n).east;unfold Socket.west Socket.port Copper.port;omega)
    ((socket s n).dyad j)

def sender : Clock where
  x := seed s n w
  d := 0
  P := stride s n
  E := age 0 w
  B := (unit s n w).distance
  H := (unit s n w).fixed (mult s n)
  L j := by
    rw [stride,Nat.mul_comm (socket s n).period,Nat.mul_assoc]
    exact (Fuse.oddChange ((unit s n w).change j) (odd s n)).1

theorem loaded : Queue.Binary.Loaded (sender s n w) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change seed s n w (0+↑i)=_
  rw [header _ _ _ _ (by omega),Socket.base,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega]
  change ((Queue.Fast.raw program)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem tap (i : Nat) (l : i≤rank s n+1) :
    (sender s n w).tap i=(clock s n).tap i := by
  have h := (clock s n).front (entry s n w) i
  rw [(clock s n).add] at h
  apply ((sender s n w).change _).unique
  change Rightmost (frame (seed s n w) (stride s n*2^i)) _ _
  rw [stride,Nat.mul_comm (socket s n).period,Nat.mul_assoc]
  apply Fuse.oddChange _ (odd s n)
  apply GuardMeet.transfer h
  intro j a
  apply above
  change (clock s n).tap (rank s n+1)≤j
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Int.le_of_lt a
  exact Int.le_of_lt (Int.lt_trans ((clock s n).decreasing u) a)

theorem view (j t : Nat) (l : j≤rank s n+1) :
    (sender s n w).row t ((sender s n w).tap j)=
      (clock s n).row (entry s n w+mult s n*t) ((clock s n).tap j) := by
  rw [tap _ _ _ _ l,(clock s n).add,←Nat.mul_assoc]
  apply Ruler.same (above s n w)
  change (clock s n).tap (rank s n+1)≤(clock s n).tap j
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Int.le_refl _
  exact Int.le_of_lt ((clock s n).decreasing u)

end Rule30.Copper.GuardBatch
