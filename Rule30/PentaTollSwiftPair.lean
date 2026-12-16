import Rule30.PentaTollSwiftTurn

/-! Two full turns per slot. The first turn reports and the
second either accepts a fresh eastern value or returns a protected low. Taps are at offsets
5, 8 and 69,545, all at site −1. -/
namespace Rule30.Penta.Toll.Swift
open Rule30.Two.Feedback hiding period
open Five (Held)
open Chart (Pair)
open Rule30.HiddenTile.Holly.Home (period)
open Routing.Op (Pins)
set_option Elab.async false

inductive Kind
  | skip | oneLow | oneHigh | choose | triple | stop
  deriving DecidableEq

def Kind.first : Kind → Key
  | .oneHigh | .choose => .branch
  | .triple => .burst
  | _ => .drop

def Kind.second : Kind → Key
  | .oneLow | .choose => .low
  | .triple => .last
  | .stop => .burst
  | _ => .idle

def Kind.bits (a : Kind) (p : Pair) :=
  [a.first.early p,a.first.late p,a.second.late p]

theorem Kind.enter (a : Kind) (p : Pair) : a.first.addr p=Eye.state p.1 p.2 := by
  cases a <;> rfl

theorem Kind.mark (a : Kind) (p : Pair) :
    a.second.addr p=2 ↔ (a==.stop && p.2 && !p.1)=true := by
  rcases p with ⟨_|_,_|_⟩ <;> cases a <;> decide

structure Rule where
  act : Kind
  toggle : Bool
  admit : Bool

def length := 139074
def new (x : Row) := run x 138730 220
def lights (x : Row) := [run x 5 (-1), run x 8 (-1),run x 69545 (-1)]

namespace Rule
def next (c : Rule) (p : Pair) := xor p.1 (p.2 && c.toggle)
def first (c : Rule) := c.act.first.slot c.act.second.addr
def dest (c : Rule) (p : Pair) :=
  if c.admit then Eye.launchState (c.next p) else Eye.state (c.next p) false
def second (c : Rule) := c.act.second.slot c.dest
def mid (c : Rule) (y : Row) := c.second.load (gate (if c.admit then Eye.flight y else Toll.flight y))
def load (c : Rule) (y : Row) := c.first.load (gate (Toll.flight (c.mid y)))

variable {x y : Row} {n : Nat} {c : Rule} {p : Pair}

theorem same (c : Rule) (g : Pins x n y) : Pins (c.load x) (length+n) (c.load y) := by
  have h : Pins (c.mid x) (69537+n) (c.mid y) := by
    rw [mid,mid]
    cases c.admit
    · exact Toll.same c.second g
    rw [if_pos rfl,if_pos rfl,show 69537+n=14912+(98+(54527+n)) by omega]
    exact c.second.guard (gatePins (Eye.guard g))
  rw [show length+n=69537+(69537+n) by unfold length;omega]
  exact Toll.same c.first h

theorem landing (h : Held x (c.mid y) (c.act.second.addr p)) :
    Eye.Takes (drift x 10270 (-4740)) y (c.dest p) ∧
    Held (run x period) y (Eye.state (c.next p) (c.admit && Eye.channel x)) := by
  have a : Carries c.second (c.act.second.addr p) (c.dest p) :=
    c.act.second.carries c.dest p
  by_cases l : c.admit=true
  · rw [mid,if_pos l] at h
    have w := a (y:=gate (Eye.flight y)) h
    rw [dest,if_pos l] at w
    have z := egress (y:=Eye.flight y) w
    rw [more] at z
    rw [dest,if_pos l,l,Bool.true_and]
    exact ⟨.inr ⟨c.next p,rfl,z⟩,Eye.arrival (x:=x) (y:=y) (q:=c.next p) z⟩
  rw [mid,if_neg l] at h
  have f := a.round h
  rw [dest,if_neg l] at f
  rw [Bool.eq_false_iff.mpr l]
  exact ⟨.inl (a.launch h),f⟩

structure Effect (x y : Row) (c : Rule) (p : Pair) : Prop where
  output : lights x=c.act.bits p
  launch : Eye.Takes (drift x 10270 (-4740)) (c.mid y) (c.act.second.addr p)
  landing : Eye.Takes (drift (run x period) 10270 (-4740)) y (c.dest p)
  restored : Held (run x length) y (Eye.state (c.next p) (c.admit && new x))

theorem effect (h : Held x (c.load y) (Eye.state p.1 p.2)) : Effect x y c p := by
  rw [←c.act.enter p] at h
  have a : Carries c.first (c.act.first.addr p) (c.act.second.addr p) := c.act.first.carries c.act.second.addr p
  have b : Held (run x period) (c.mid y) (c.act.second.addr p) := a.round h
  have f := c.act.first.lamps (d:=c.act.second.addr) (p:=p) (y:=gate (Toll.flight (c.mid y))) h
  have r := c.act.second.lamps (d:=c.dest) (p:=p)
    (y:=gate (if c.admit then Eye.flight y else Toll.flight y)) b
  obtain ⟨u,g⟩ := landing (c:=c) (p:=p) b
  rw [Eye.channel,←run_add,←run_add] at g
  refine ⟨?_,.inl (a.launch h),u,g⟩
  rw [lights,Kind.bits,show 69545=period+8 by decide,run_add,f.1,f.2,r.2]

end Rule
end Rule30.Penta.Toll.Swift
