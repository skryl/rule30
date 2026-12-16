import Rule30.CopperAtlasRead

/-! The pair travels from the genuine taps. The NAND packet appears before the next source command, including at the largest permitted rank gaps. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
variable (p : Program) (w : Word)
open Dart (flight distance latency upperPin lowerPin ordinary)
variable (a b : Bool)
def delay := flight ((layout p w a b).g a)
def emitted := tick p w a b+delay p w a b+latency ((layout p w a b).g a)

theorem across (u : Bool) (t : Nat) (l : t≤delay p w a b) :
    let x := (layout p w a b).takeoff a b u
    run x t ((layout p w a b).upper a-↑t)=u ∧ run x t ((layout p w a b).lower a+↑t)=(!b) := by
  let s := layout p w a b
  dsimp only
  rw [Dart.Socket.departureAt,Copper.translate,Copper.translate]
  have h : s.base a+(s.upper a-↑t)=0-↑t := by unfold Dart.Socket.upper;omega
  have g : s.base a+(s.lower a+↑t)=0-↑(distance s.c a)+↑t := by
    unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.g;omega
  rw [h,g]
  exact ⟨upperPin s.c a b u t l,lowerPin s.c a b u t l⟩

theorem trail (t : Nat) (l : t≤delay p w a b) :
    let x := run (seed p w a b) (tick p w a b+t)
    let c := sender p w a b
    let v := tick p w a b
    x (c.tap (send p w+1)+↑v-↑t)=a ∧ x (c.tap (send p w+2)+↑v+↑t)=(!b) := by
  have u := across p w a b a t l
  have z : (layout p w a b).takeoff a b a=run (seed p w a b) (tick p w a b) := by
    rw [Dart.Socket.departureAt,Dart.ordinary]
    exact ((layout p w a b).installed a b).symm
  dsimp only at u ⊢
  rw [z,←run_add] at u
  rwa [(ranks p w a b).1,(ranks p w a b).2]

theorem packet (e : active a b) :
    let s := layout p w a b
    let x := seed p w a b
    let d := (41:Int)*↑(links p w a b)
    trace (run x (tick p w a b+delay p w a b)) d 2 (latency (s.g a)) ∧
      Queue.Tower.Sentry.Canal.Pulse (run x (emitted p w a b)) d := by
  let s := layout p w a b
  obtain ⟨u,v⟩ := Dart.send (s.mounted a b) (s.positive a) e
  rw [←run_add] at v
  exact ⟨u,v⟩


theorem sourceTime : emitted p w a b<time p w a b (send p w+1) := by
  let k := send p w
  let v := b::true::true::false::GuardFork.blocks (second p) w
  obtain ⟨_,f,t,_,mv,d,_⟩ := advance p w a b k (ready p w a b)
  rw [show current p w a b k=cfg p 10 (a::v) from decision p w a b] at f
  have e : t=Queue.Binary.cost (program p) k a v := by
    apply Eq.symm
    apply (mv _).mp
    refine ⟨k,a,v,?_,(Queue.Binary.duration _ (table p w a b) ..).symm⟩
    rw [Queue.Fast.shape,Queue.Fast.size];exact f
  have q : 2^k≤t := by rw [e,Queue.Binary.cost,Queue.Binary.pop];split <;> omega
  have q₁ := Nat.mul_le_mul_left (stride p w) q
  have q₂ : 0<period p w*2^k := Nat.mul_pos (positive p w) (Nat.two_pow_pos _)
  have q₃ : stride p w*2^k=101*(period p w*2^k) := by
    rw [stride,Nat.mul_comm (period p w),Nat.mul_assoc]
  have j : delay p w a b≤2*(period p w*2^(k+1)) := by
    have y : (layout p w a b).g a≤4*(stage p w).period :=
      (Dart.range (target p w a b) a).2
    rw [speed] at y
    change (layout p w a b).g a≤4*(period p w*2^(k+1)) at y
    unfold delay flight;omega
  rw [Nat.pow_succ,←Nat.mul_assoc (period p w)] at j
  change strobe p w a b k+t=strobe p w a b (k+1) at d
  change tick p w a b+delay p w a b+latency ((layout p w a b).g a)<time p w a b (k+1)
  rw [tick,time,time,←d,Nat.mul_add]
  change stride p w*strobe p w a b k+_+_ < _
  unfold latency;split <;> omega

end Rule30.Copper.Atlas
