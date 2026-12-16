import Rule30.CopperAnthemNand

/-! One calendar fixed by the number of halving passes and skipped cycles. No input symbol is supplied to the odd-rate calibration or the date selection. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

def delta (g : Grid) (i b : Nat) := (i+2*g.D*b-b)%(2*g.D)
theorem width (g : Grid) (i b : Nat) : delta g i b<2*g.D := by
  have : 0<g.D := Nat.two_pow_pos _
  exact Nat.mod_lt _ (by omega)

theorem align {g : Grid} {f : Nat → Bool} (h : g.Anti f) (i b a : Nat) :
    f (b+delta g i b+a)=f (i+a) := by
  let n := i+2*g.D*b-b
  have e : b≤2*g.D*b :=
    Nat.le_mul_of_pos_left _ (by have : 0<g.D := Nat.two_pow_pos _;omega)
  have d : delta g i b+2*g.D*(n/(2*g.D))=n := Nat.mod_add_div _ _
  have l : b+n=i+2*g.D*b := by unfold n;omega
  rw [←Grid.reset h _ (n/(2*g.D)),
    show b+delta g i b+a+2*g.D*(n/(2*g.D))=i+a+2*g.D*b by omega,Grid.reset h]

def host (h n t : Nat) : Socket := ⟨p,K h n,t,0⟩

variable (h n : Nat)
def ref (t : Nat) :=
  let q := host h n 0
  q.clock.row (q.bias+t) q.ray

theorem anti : (grid h n).Anti (ref h n) := by
  let q := host h n 0
  intro t
  change q.clock.row (q.bias+(t+2^(q.command+1))) (q.clock.tap (q.command+1))=_
  rw [←Nat.add_assoc,Bool.eq_not_of_ne (q.clock.front _ _).1]
  rfl

def sampled := sample (ref h n) (factor h)
def rate := speed (grid h n) (sampled h n)
def start := factor h*phase (grid h n) (sampled h n)

theorem odd : rate h n%2=1 := oddSpeed _ _
theorem large : 3≤rate h n := three _ _
theorem positive : 0<rate h n := by have := large h n;omega

def unit := rate h n*2^K h n
def reserve := unit h n*131591
def baseline := shift (host h n 0) (rate h n)+rate h n*age 0 (tape h false false)+reserve h n
def delay := reserve h n+delta (grid h n) (start h n) (baseline h n)
def rig := host h n (delay h n)
def row (x y : Bool) := Quartet.mounted (rig h n) (rate h n) (tape h x y)

theorem duration : (rig h n).elapsed=delay h n :=
  Unison.resetTime (host h n 0) (delay h n)

theorem limits : reserve h n≤delay h n ∧ delay h n<reserve h n+4*2^K h n := by
  have v := width (grid h n) (start h n) (baseline h n)
  rw [Grid.twice,show (grid h n).k=K h n from rfl] at v
  unfold delay
  omega

theorem measure (t : Nat) (u : Word) (k : Nat) :
    Unison.measure (host h n t) (adapter (host h n t) (rate h n) u) k=
      ref h n (shift (host h n 0) (rate h n)+rate h n*age 0 u+k) := by
  rw [Unison.measure,entry _ _ (odd h n)]
  unfold ref Socket.ray shift Socket.bias
  dsimp only
  rw [show (host h n t).clock=(host h n 0).clock from rfl,
    show (host h n t).command=(host h n 0).command from rfl,
    Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]

theorem contact (x y : Bool) :
    let q := rig h n
    run (row h n x y) q.tick (Chant.port q)=nand x y := by
  dsimp only
  rw [row,Quartet.mounted,Unison.readPort,duration,rig,measure,affine h n,Nat.mul_add]
  have w : shift (host h n 0) (rate h n)+
      (rate h n*age 0 (tape h false false)+rate h n*(factor h*(grid h n).diff x y))+delay h n=
      baseline h n+delta (grid h n) (start h n) (baseline h n)+rate h n*(factor h*(grid h n).diff x y) := by
    unfold baseline delay
    unfold baseline
    omega
  rw [w,align (anti h n)]
  exact tuned (anti h n) (factorOdd h) x y

end Rule30.Copper.Anthem
