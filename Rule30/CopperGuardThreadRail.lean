import Rule30.CopperGuardCompactSize

/-!
A reusable physical strobe with an odd multiplier and a single
compact station. The raw loader is total on all finite words.
It installs a single program, layout, geometry and date.
-/
namespace Rule30.Copper.GuardThread

structure Rail where
  prog : CTS.Program
  K : Nat
  p : Nat
  D : Nat
  legal : p%4=1

end Rule30.Copper.GuardThread

namespace Rule30.Copper.GuardThread.Rail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)
open GuardFork (Socket)

variable (r : Rail)

def socket : Socket := ⟨r.prog,r.K,r.p*r.D,0⟩
def clock := r.socket.clock
def stride := r.socket.period*r.p
def entry (w : Word) := GuardBatch.bias r.clock r.K+r.p*age 0 w
def original (w : Word) := r.clock.row (r.entry w)
def seed (w : Word) := Copper.plug (r.original w) r.socket.ray r.socket.tick
def panel (w : Word) := Coupler.Panel (run (r.seed w) r.socket.tick) r.socket.port

variable (w : Word)

theorem odd : r.p%2=1 := by have := r.legal;omega

theorem positive : 0<r.stride :=
  Nat.mul_pos (Nat.two_pow_pos _) (by have := r.odd;omega)

theorem date : r.socket.tick=r.stride*r.D := (Nat.mul_assoc _ _ _).symm

theorem above (i : Int) (h : r.socket.ray≤i) :
    r.seed w i=r.original w i := Copper.upper _ _ _ _ _ h

theorem fit : r.panel w := (Copper.fit _ _ _).1

theorem below : Canal.Lower (r.seed w) r.socket.west 4 :=
  Copper.rewound (show Coupler.Panel _ _ from r.fit w).1

theorem header (i : Int) (h : 0≤i) : r.seed w i=r.socket.base i := by
  rw [r.above _ _ (Int.le_trans r.socket.east h)]
  exact r.clock.fixed _ _ h

theorem stable (i : Int) (h : 0≤i) :
    frame (r.seed w) r.socket.period i=r.seed w i := by
  rw [Ruler.same (r.header w) _ _ h,r.socket.returns _ h,r.header _ _ h]

def unit : Clock where
  x := r.seed w
  d := 0
  P := r.socket.period
  E := age 0 w
  B j := Copper.locate (r.seed w) 0 r.socket.west (r.socket.period*2^j)
  H := r.stable w
  L j := Copper.found (r.below w)
    (by have := r.socket.east;unfold Socket.west Socket.port Copper.port;omega)
    (r.socket.dyad j)

def sender : Clock where
  x := r.seed w
  d := 0
  P := r.stride
  E := age 0 w
  B := (r.unit w).distance
  H := (r.unit w).fixed r.p
  L j := by
    rw [stride,Nat.mul_comm r.socket.period,Nat.mul_assoc]
    exact (Fuse.oddChange ((r.unit w).change j) r.odd).1

theorem loaded : Queue.Binary.Loaded (r.sender w) r.prog := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change r.seed w (0+↑i)=_
  rw [r.header _ _ (by omega),Socket.base,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega]
  change ((Queue.Fast.raw r.prog)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem tap (i : Nat) (l : i≤r.K+1) :
    (r.sender w).tap i=r.clock.tap i := by
  have h := r.clock.front (r.entry w) i
  rw [r.clock.add] at h
  apply ((r.sender w).change _).unique
  change Rightmost (frame (r.seed w) (r.stride*2^i)) _ _
  rw [stride,Nat.mul_comm r.socket.period,Nat.mul_assoc]
  apply Fuse.oddChange _ r.odd
  apply GuardMeet.transfer h
  intro j a
  apply r.above
  change r.clock.tap (r.K+1)≤j
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · exact Int.le_of_lt a
  exact Int.le_of_lt (Int.lt_trans (r.clock.decreasing u) a)

def lodge : GuardCompact.Lodge where
  time := r.socket.tick
  port := r.socket.port
  roof := ↑r.socket.width
  load := r.seed
  panel := r.fit
  clear v i l := by
    rw [r.header _ _ (by omega)]
    exact r.socket.north _ l

def row := (GuardCompact.encoding r.lodge).row w
def station := GuardCompact.station r.lodge
def origin := GuardCompact.origin r.lodge
def due := GuardCompact.due r.socket.tick

theorem moved (t : Nat) (i : Int) :
    (r.sender w).row t i=run (r.row w) (r.stride*t) (i-r.station+↑(r.stride*t)) :=
  (GuardCompact.physical r.lodge w (r.stride*t) i).symm

theorem position : r.socket.ray-r.station+↑r.socket.tick=r.origin := by
  have e : r.station+r.origin=r.socket.port+31 := GuardCompact.position r.lodge
  have := r.socket.position
  omega

end Rule30.Copper.GuardThread.Rail
