import Rule30.QueueDialDuskBudget

/-! The active two slots return the actual head on the first unequal pair. The third returns that head XOR the western phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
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

theorem left : tap w n+68<0 := negative w _ (by unfold rank;omega)

theorem key : -↑(target w n)=tap w n := by
  have g := left w n
  unfold target;omega

theorem ahead : entry w n≤target w n := by
  have f := key w n
  have g := left w n
  cases n with
  | zero => rw [entry];omega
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
    Rightmost (q.row (offset w+(a+h*6))) (q.row (offset w+(a+h*4))) (tap w n) := by
  intro q a h
  have g := doubles w n
  rw [show a+h*6=a+h*4+2^(rank w n+1) by unfold h;omega]
  rw [←Nat.add_assoc (offset w)]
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


def report (m : Bool) (j : Nat) (b : Bool) := (b ^^ part m j) ^^ m

theorem actual (m : Bool) (j : Nat) (b : Bool) (h : j%3≠2) : report m j b=b := by
  rw [report,part,if_neg h];cases b <;> cases m <;> rfl

theorem twice (m : Bool) (j : Nat) (b : Bool) : report m j (report m j b)=b := by
  unfold report
  cases part m j <;> cases m <;> cases b <;> rfl

theorem raw (b : Bool) (v : Word) (y : flow p w n=b::v) :
    (early (stream p w) (mark p w n (target w n)) (front w n)==sky (-↑(target w n)))=report (mask w) n b := by
  let q := clock w
  let c := b ^^ part (mask w) n
  let z := veil (mask w) (n+1) v
  have l := Nat.lt_of_lt_of_le (deep w n) (ahead w n)
  have e : age p w n+front w n*4=2^(rank w n+1)*(5+c.toNat+4*body z) := by
    rw [age,release,y,show veil (mask w) n (b::v)=c::z from rfl,body,doubles,front,
      Nat.mul_comm 2 (2^rank w n),Nat.mul_assoc,←Nat.mul_add]
    congr 1;omega
  have f := q.stride (offset w) (rank w n+1) (5+c.toNat+4*body z)
  rw [root w,show q.tap (rank w n+1)=tap w n from rfl] at f
  rw [early,sample _ _ _ _ l _ (by omega),key,e,f,bias w _ (left w n)]
  change (((sky (tap w n) ^^ mask w) ^^ decide ((5+c.toNat+4*body z)%2=1))==sky (tap w n))=(c ^^ mask w)
  cases c <;> cases mask w <;> cases sky (tap w n) <;> simp <;> omega


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
