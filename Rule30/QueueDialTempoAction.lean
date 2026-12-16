import Rule30.QueueDialTempoParse

/-! Each new wait is the ordinary wait plus a nonnegative correction. The table is physically read from the same moving frame. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Duplex (Good P block rank)


def offset (k : Nat) (v : Word) := 2^(k+2)*charge k v
def correction (k : Nat) (x y : Word) := offset (k+1) y-offset k x
def cost (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) :=
  Binary.cost p k b v+correction k (b::v) (v++Binary.emit p k b)
def delay (c : Clock) (s : List Nat) (x : Row) (k : Nat) (b : Bool) (v : Word) :=
  let u := if b then Fast.fetchRaw s (Binary.table c s.sum x) (3*k) else []
  Binary.wait c s x k b v + correction k (b::v) (v++u)
def Advances (c : Clock) (s : List Nat) (x : Row) (d : Nat) :=
  ∃k b v,probe c s.sum x k (b::v)=true ∧ d=delay c s x k b v

theorem more (k : Nat) (u v : Word) : offset k u≤offset (k+1) v := by
  rw [offset,offset,show k+1+2=k+2+1 by omega,Nat.pow_succ 2 (k+2),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := limit k u;have := sufficient k v;omega

theorem enough (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) : 2^k≤cost p k b v := by
  have t : 2^k≤Binary.pop k b := by rw [Binary.pop];cases b <;> simp <;> omega
  unfold cost Binary.cost;omega

theorem step (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) :
    stamp k (b::v)+cost p k b v=stamp (k+1) (v++Binary.emit p k b) := by
  have z := more k (b::v) (v++Binary.emit p k b)
  rw [delayed,delayed,cost,correction,←(Binary.crossed p k b v).2]
  unfold offset at *;omega

theorem reads {c : Clock} {p : CTS.Program} (g : Binary.Loaded c p) (n k : Nat) (b : Bool) (v : Word) :
    delay c (shape p) (c.row n) k b v=cost p k b v := by
  rw [delay,Binary.duration _ g,Binary.read _ g,Fast.fetched]
  rfl

theorem action {c : Clock} {p : CTS.Program} (g : Binary.Loaded c p) {n k : Nat} {b : Bool} {v : Word}
    (e : c.E+n=stamp k (b::v)) (l : (b::v).length≤Binary.capacity c (raw p).length k) (d : Nat) :
    Advances c (shape p) (c.row n) d ↔ d=cost p k b v := by
  have a : (shape p).sum=(raw p).length := Fast.size _
  constructor
  · rintro ⟨j,f,u,z,rfl⟩
    rw [a] at z
    obtain ⟨rfl,r⟩ := (parsed e l _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj r
    exact reads g ..
  rintro rfl
  exact ⟨k,b,v,by rw [a];exact (parsed e l ..).mpr ⟨rfl,rfl⟩,(reads g ..).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
