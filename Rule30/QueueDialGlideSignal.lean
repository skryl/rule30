import Rule30.QueueDialGlideBudget

/-! Each probe uses two real readings on the fixed path. Its first inequality locates and orients the live head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit

def early (x : Nat → Bool) (t h : Nat) := x (t+h*4)
def late (x : Nat → Bool) (t h : Nat) := x (t+h*6)
variable (p : CTS.Program) (w : Word) (n : Nat)

def target := (-Coast.key p w n).toNat
def entry (p : CTS.Program) (w : Word) : Nat → Nat
  | 0 => 1
  | m+1 => target p w m+1
def stamp := mark p w n (entry p w n)

theorem key : -↑(target p w n)=Coast.key p w n := by
  have := Coast.negative p w n
  unfold target;omega

theorem ahead : entry p w n≤target p w n := by
  have g := Coast.start p w n
  have f := Coast.advance p w n
  cases n <;> rw [Coast.entry] at f g <;> rw [entry] <;> unfold target <;> omega

theorem deep : n<entry p w n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => have := ahead p w n;rw [entry];omega

theorem changes :
    let q := unitClock p w
    let a := Gauge.age p w n
    let h := H p w n
    Rightmost (q.row (a+h*6)) (q.row (a+h*4)) (Coast.key p w n) := by
  intro q a h
  have g := Coast.doubles p w n
  rw [show a+h*6=a+h*4+2^(Gauge.rank p w n+1) by unfold h;omega]
  exact q.front ..

theorem clear (d : Nat) (l : n<d) (u : d<target p w n) :
    early (stream p w) (mark p w n d) (H p w n)=late (stream p w) (mark p w n d) (H p w n) := by
  have f := key p w n
  rw [early,late,sample _ _ _ _ l _ (by omega),sample _ _ _ _ l _ (by omega)]
  exact ((changes p w n).2 _ (by omega)).symm

theorem crossed :
    early (stream p w) (mark p w n (target p w n)) (H p w n)≠
    late (stream p w) (mark p w n (target p w n)) (H p w n) := by
  have l := Nat.lt_of_lt_of_le (deep p w n) (ahead p w n)
  rw [early,late,sample _ _ _ _ l _ (by omega),sample _ _ _ _ l _ (by omega),key]
  exact Ne.symm (changes p w n).1

theorem raw (b : Bool) (v : Word) (y : flow p w n=b::v) :
    (early (stream p w) (mark p w n (target p w n)) (H p w n)==rail (-↑(target p w n)))=b := by
  let q := unitClock p w
  have l := Nat.lt_of_lt_of_le (deep p w n) (ahead p w n)
  have e : Gauge.age p w n+H p w n*4=2^(Gauge.rank p w n+1)*(5+b.toNat+4*body v) := by
    rw [Gauge.age,release,y,body,Coast.doubles,Gauge.front,Nat.mul_comm 2 (2^Gauge.rank p w n),
      Nat.mul_assoc,←Nat.mul_add]
    congr 1;omega
  have f := q.stride 0 (Gauge.rank p w n+1) (5+b.toNat+4*body v)
  rw [Nat.zero_add,q.zero,show q.tap (Gauge.rank p w n+1)=Coast.key p w n from rfl] at f
  rw [early,sample _ _ _ _ l _ (by omega),key,e,f,←Gauge.fixed p w _ (Coast.negative p w n)]
  change ((q.x (Coast.key p w n) ^^ decide ((5+b.toNat+4*body v)%2=1)) == q.x (Coast.key p w n))=b
  cases b <;> cases q.x (Coast.key p w n) <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
