import Rule30.CopperGuardTrackPass

/-!
Although only powers of two enter the four-state pass, every
raw input gives a distinct physical initial row at each width.
An absolute site of the header separates any two initial epochs.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

open Queue.Binary (age body)

theorem coding (x y : Word) (e : input x=input y) : x=y := by
  induction x generalizing y with
  | nil => exact ((Weave.empty y).mp e.symm).symm
  | cons a x ih =>
    cases y with
    | nil => exact (List.cons_ne_nil _ _ ((Weave.empty _).mp e)).elim
    | cons b y =>
      rw [input,input,List.flatMap_cons,List.flatMap_cons] at e
      have g : a=b := by
        cases a <;> cases b <;> first | rfl | simp [letter] at e
      rw [g] at e
      rw [g,ih y (List.append_cancel_left e)]

theorem room (s : GuardFork.Socket) : s.width<s.period := by
  have g : s.halves<2^s.halves := Nat.lt_two_pow_self
  have y : 2^(s.halves+1)≤s.period := Nat.pow_le_pow_right (by decide)
    (show s.halves+1≤s.power by unfold GuardFork.Socket.power;omega)
  have z : s.width≤2*s.halves := by unfold GuardFork.Socket.halves;omega
  rw [Nat.pow_succ] at y
  omega

variable (d : Driver) (P w : Word) {h : Nat} (a : 10≤h) (l : w.length=size h)

theorem high (i : Int) (u : 0≤i) :
    let b := rig d P w a
    boot d P w a l (b.point (date d P w a 0) (b.crown+i))=b.socket.base i := by
  dsimp only
  let b := rig d P w a
  have f : (b.clock (input w)).row (b.stamp (input w) 0) (b.crown+i)=
      b.line (b.crown+i) := by
    rw [b.row_eq]
    exact b.baseClock.fixed _ _ (by change b.crown≤_;omega)
  change run b.row (b.commandAt (input w) 0)
    (b.point (b.commandAt (input w) 0) (b.crown+i))=b.socket.base i
  rw [b.moving,f,b.header _ (by omega),Board.top,show b.crown+i-b.crown=i by omega]

theorem visible : (rig d P w a).socket.base 2=true := by
  change ((Queue.Fast.raw (source P))[2]?).getD false=true
  rfl

theorem absolute (a : 10≤h) :
    date d P w a 0=(rig d P w a).rate*age 0 (input w) := by
  have g := Queue.Binary.reaches ((rig d P w a).initialAge (input w))
    (p:=source P) (k:=0) (fun _ e => (Nat.not_lt_zero _ e).elim)
  exact congrArg ((rig d P w a).rate*·) g.2.1

theorem separates (v : Word) (f : v.length=size h)
    (g : age 0 (input w)<age 0 (input v)) :
    boot d P w a l≠boot d P v a f := by
  intro c
  let b := rig d P w a
  let y := rig d P v a
  have k : b.crown=y.crown := by
    change (2:Int)*↑(GuardDuet.span (maps d w h).length)+35=
      2*↑(GuardDuet.span (maps d v h).length)+35
    rw [span,span]
  have q : date d P w a 0+b.socket.width<date d P v a 0 := by
    rw [absolute d P w a,absolute d P v a]
    have z := Nat.mul_le_mul_left b.rate g
    rw [Nat.mul_succ] at z
    have m : b.socket.width<b.rate := room _
    change b.rate*_+_<b.rate*_
    omega
  let j : Int := ↑(date d P v a 0)-↑(date d P w a 0)+2
  have t : ↑b.socket.width≤j := by unfold j;omega
  have z := high d P w a l j (by omega)
  change boot d P w a l (b.point _ (b.crown+j))=b.socket.base j at z
  rw [c,b.socket.north _ t,Board.point,k,show b.shift=y.shift from rfl,
    show y.crown+j+↑(date d P w a 0)-y.shift=y.point (date d P v a 0) (y.crown+2)
      by unfold Board.point j;omega,high d P v a f 2 (by decide),visible] at z
  contradiction

theorem injective (a : 10≤h) (v : Word) (f : v.length=size h)
    (l : w.length=size h) (g : (encoding d P).row w=(encoding d P).row v) : w=v := by
  rw [installed d P w a l,installed d P v a f] at g
  rcases Nat.lt_trichotomy (age 0 (input w)) (age 0 (input v)) with u|u|u
  · exact (separates d P w a l v f u g).elim
  · apply coding
    apply Queue.Binary.injective
    rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at u
    omega
  exact (separates d P v a f w l u g.symm).elim

end Rule30.Copper.GuardTrack
