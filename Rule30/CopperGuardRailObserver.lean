import Rule30.CopperGuardRailTail

/-!
A finite observer gets the actual Rail neighborhood, and may
additionally use the age in the shared master trajectory. The local
restriction permits a fixed radius plus the widening master aperture.
It does not pass the current hold signal as a separate input.
-/
namespace Rule30.Copper.GuardRail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false

variable {m : Nat}
structure Machine (m : Nat) where
  init : Word → Fin m
  feed : Nat → Row → Fin m → Fin m

variable (p : Program) (d : Machine m) (r : Nat) (w : Word)
def Reads :=
  ∀a x y,(∀i : Int,(-↑r≤i ∧ i≤↑r) ∨ Window p a i → x i=y i) → d.feed a x=d.feed a y

def watch : Run m
  | 0 => d.init w
  | t+1 => d.feed (shift p w+t) (view p ((Queue.code p).row w) t) (watch t)

def master : Next m := fun a => d.feed a (view p (base p) a)
def entry : Entry m := ⟨shift p w+cutoff p w r,watch p d w (cutoff p w r)⟩

theorem sameInput (h : Reads p d r) {t : Nat} (u : cutoff p w r≤t) :
    d.feed (shift p w+t) (view p ((Queue.code p).row w) t)=master p d (shift p w+t) := by
  apply h
  rintro i (⟨a,b⟩|a)
  · exact fixed p w u i a b
  exact same p w u i a

theorem joined (h : Reads p d r) (t : Nat) :
    path (promote (master p d)) (entry p d r w) ((entry p d r w).start+t)=
      some (watch p d w (cutoff p w r+t)) := by
  induction t with
  | zero => exact GuardSuffix.prior _ _ _ (Nat.le_refl _)
  | succ t ih =>
    rw [←Nat.add_assoc,GuardSuffix.later _ _ _ (by omega),ih,←Nat.add_assoc,
        watch,sameInput p d r w h (by omega)]
    change some (master p d (shift p w+cutoff p w r+t) _)=_
    rw [Nat.add_assoc]

theorem covers (h : Reads p d r) {a : Run m → Prop} (g : Tail a) :
    a (states (master p d) (entry p d r w)) ↔ a (watch p d w) := by
  apply g _ _ (entry p d r w).start (cutoff p w r)
  intro n
  have b := joined p d r w h n
  rwa [whole,Option.some.injEq] at b

def probe (yes no : List (Entry m)) := test (promote (master p d)) yes no (entry p d r w)

theorem reduces (h : Reads p d r) {a : Run m → Prop} (g : Tail a) :
    ∃yes no : List (Entry m),yes.length≤m ∧ no.length≤m ∧
      ∀v,Solves (probe p d r v yes no) (a (watch p d v)) := by
  obtain ⟨u,v,i,j,f⟩ := advice _ (total (master p d)) _ (invariant _ g)
  refine ⟨u,v,i,j,?_⟩
  intro b
  rw [←covers p d r b h g]
  exact f _

end Rule30.Copper.GuardRail
