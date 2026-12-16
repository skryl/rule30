import Rule30.QueueDialMirrorBudget

/-! The first unequal pair on the public path decodes the unmasked head directly against a fixed period-six reference. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

variable (p : CTS.Program) (w : Word) (n : Nat)

def tap := (clock w).tap (rank w n+1)
def target := (-tap w n).toNat
def entry (w : Word) : Nat → Nat
  | 0 => 1
  | m+1 => target w m+1
def stamp := mark p w n (entry w n)

theorem left : tap w n<seam w := negative w _ (by unfold rank;omega)

theorem key : -↑(target w n)=tap w n := by
  have g := left w n
  unfold seam at g
  unfold target;split at g <;> omega

theorem ahead : entry w n≤target w n := by
  have f := key w n
  have g := left w n
  cases n with
  | zero => rw [entry];unfold seam at g;split at g <;> omega
  | succ k =>
    rw [entry]
    have z : tap w (k+1)<tap w k := (clock w).decreasing (by unfold rank;omega)
    have := key w k;omega

theorem doubles : 2^(rank w n+1)=2*front w n := by rw [Nat.pow_succ'];rfl

theorem deep : n<entry w n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => have := ahead w n;rw [entry];omega

theorem changes :
    let q := clock w
    let a := age p w n
    let h := front w n
    Rightmost (q.row (a+h*6)) (q.row (a+h*4)) (tap w n) := by
  intro q a h
  have g := doubles w n
  rw [show a+h*6=a+h*4+2^(rank w n+1) by unfold h;omega]
  exact q.front ..

theorem clear (d : Nat) (l : n<d) (u : d<target w n) :
    early (stream p w) (mark p w n d) (front w n)=late (stream p w) (mark p w n d) (front w n) := by
  have f := key w n
  rw [early,late,sample _ _ _ _ l _ (by omega),sample _ _ _ _ l _ (by omega)]
  exact ((changes p w n).2 _ (by omega)).symm

theorem crossed :
    early (stream p w) (mark p w n (target w n)) (front w n)≠
    late (stream p w) (mark p w n (target w n)) (front w n) := by
  have l := Nat.lt_of_lt_of_le (deep w n) (ahead w n)
  rw [early,late,sample _ _ _ _ l _ (by omega),sample _ _ _ _ l _ (by omega),key]
  exact Ne.symm (changes p w n).1


theorem raw (b : Bool) (v : Word) (y : flow p w n=b::v) :
    (early (stream p w) (mark p w n (target w n)) (front w n)==sky (-↑(target w n)))=b := by
  let q := clock w
  let c := b ^^ mask w
  let z := hide (mask w) v
  have l := Nat.lt_of_lt_of_le (deep w n) (ahead w n)
  have e : age p w n+front w n*4=2^(rank w n+1)*(5+c.toNat+4*body z) := by
    rw [age,release,y,show hide (mask w) (b::v)=c::z from rfl,body,doubles,front,
      Nat.mul_comm 2 (2^rank w n),Nat.mul_assoc,←Nat.mul_add]
    congr 1;omega
  have f := q.stride 0 (rank w n+1) (5+c.toNat+4*body z)
  rw [Nat.zero_add,q.zero,show q.tap (rank w n+1)=tap w n from rfl] at f
  rw [early,sample _ _ _ _ l _ (by omega),key,e,f,bias w _ (left w n)]
  unfold c
  cases b <;> cases mask w <;> cases sky (tap w n) <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
