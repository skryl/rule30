import Rule30.WatchHeadCanalSoloEdgeTrack

/-! A second generated pin, just beyond the 32 cells following
the socket. Nothing in the previous 124 cells distinguishes the inputs
at any of the 21 visits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

def common := 0x3cbbc947e042ff139c3f7ff2a9c7f2a
def target (branch pin : Bool) :=
  join 1 125 (join 1 124 common pin.toNat) (if branch then 0xc else 0x29)
def takeoff (b : Bool) := if b then [148,144,139,131] else [148,143,140,131]

theorem arrival (b : Bool) : path 124 153 (gate (!b)) (takeoff b)=true ∧
    agree 131 (roll (gate (!b)) 4) (target b b)=true := by
  cases b <;> decide +kernel

variable {x y : Row} {j : Int} {b c : Bool}

theorem suffix (h : Prefix x j 153 (gate (!b))) :
    Prefix (run x 44) (j+4) 131 (target b b) ∧
    ∀i<4,Prefix (run x (11*i)) (j+↑i) 124 (roll (gate false) i) := by
  have f := follow h (arrival b).1
  rw [show (takeoff b).length=4 by cases b <;> decide,
    show endWidth 153 (takeoff b)=131 by cases b <;> decide] at f
  refine ⟨f.1.shorten (by decide) (arrival b).2,?_⟩
  intro i l
  have a : ∀b,∀k : Fin 4,agree 124 (roll (gate (!b)) k.val) (roll (gate false) k.val)=true := by
    decide +kernel
  exact (f.2 i l).shorten (by decide) (a b ⟨i,l⟩)

theorem arrives (h : Prefix x j 343 (source b)) :
    Prefix (run x 440) (j+40) 131 (target b b) := by
  have a := (suffix (route h).1).1
  rw [←run_add,show j+36+4=j+40 by omega] at a
  exact a

theorem copied (h : Prefix x j 343 (source b)) :
    run x 440 (j+164)=b := by
  have q := (arrives h).packet 124 (by decide)
  rw [show j+40+↑(124:Nat)=j+164 by omega] at q
  exact q.symm.trans (by cases b <;> decide +kernel)

def template (i : Nat) :=
  if i<36 then roll (source false) i
  else if i<40 then roll (gate false) (i-36) else common

theorem snapshot (h : Prefix x j 343 (source b)) (i : Nat) (l : i≤40) :
    Prefix (run x (11*i)) (j+↑i) 124 (template i) := by
  rw [template]
  split
  · rename_i g
    have a : ∀b,∀k : Fin 36,agree 124 (roll (source b) k.val) (roll (source false) k.val)=true := by
      decide +kernel
    exact ((route h).2 i g).shorten (by decide) (a b ⟨i,g⟩)
  split
  · have q := (suffix (route h).1).2 (i-36) (by omega)
    rw [←run_add,show 396+11*(i-36)=11*i by omega,show j+36+↑(i-36)=j+↑i by omega] at q
    exact q
  rw [show i=40 by omega]
  exact (arrives h).shorten (by decide) (by cases b <;> decide +kernel)

theorem indistinguishable (h : Prefix x j 343 (source false)) (g : Prefix y j 343 (source true))
    (l : 137≤j) :
    Alarm x ∧ ¬Alarm y ∧
    (∀i≤40,∀r : Nat,r<124 → run x (11*i) (j+↑i+↑r)=run y (11*i) (j+↑i+↑r)) ∧
    run x 440 (j+164)≠run y 440 (j+164) := by
  refine ⟨(station h l).2 rfl,Armed.quiet (unmarked g l),?_,by rw [copied h,copied g];decide⟩
  intro i hi r hr
  exact ((snapshot h i hi).packet r hr).symm.trans ((snapshot g i hi).packet r hr)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
