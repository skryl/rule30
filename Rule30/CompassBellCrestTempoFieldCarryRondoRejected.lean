import Rule30.CompassBellCrestTempoFieldCarryRondoListen

/-! Permanent locks never admit even the seven-site signature of an active parse. Check its absence on every tick on the way to the locks as well. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

def Mute (x : Row) (b : Int) := ∀t,¬Signature (run x t) b

def clean : Stage → List Stage → Bool
  | _,[] => true
  | d,e::ds => (decide (7≤d.width) && d.free.all fun v =>
      decide (d.val v%128≠0x23)) && clean e ds

variable {x : Row} {b : Int} {p t : Nat} {w : Input}

theorem noMatch (a : Canal.Locked x b p) : ¬Signature x b := by
  have v : ∀i : Fin 13,∀z∈Canal.safe i.val,z%128≠0x23 := by decide +kernel
  obtain ⟨_,z,h,g⟩ := a
  exact reject g (by decide) (v ⟨_,by omega⟩ _ h)

theorem safe (a : Canal.Locked x b p) : Mute x b := by
  have v (t : Nat) : Canal.Locked (run x t) b (p+t) := by
    induction t with
    | zero => exact a
    | succ t ih => exact ih.step.2
  intro i
  exact noMatch (v i)

theorem safeTable {d : Stage} {ds : List Stage}
    (a : Lower x b p) (f : d.holds x b) (q : shut p d ds=true)
    (g : clean d ds=true) : Mute x b := by
  induction ds generalizing x p d with
  | nil =>
    rw [shut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    obtain ⟨v,h,u⟩ := f
    apply safe (p:=p)
    refine ⟨a,d.val v%2^11,of_decide_eq_true (q.2 _ h),?_⟩
    intro i l
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact u i (by have := q.1;omega)
  | cons e es ih =>
    rw [shut,Bool.and_eq_true] at q
    rw [clean,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
    obtain ⟨_,u,v⟩ := Stage.advance a f q.1
    intro t
    cases t with
    | zero =>
      obtain ⟨z,h,r⟩ := f
      exact reject r g.1.1 (of_decide_eq_true (g.1.2 _ h))
    | succ t =>
      rw [show t+1=1+t by omega,run_add]
      exact ih u v q.2 g.2 t

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
theorem clear : clean gate24 gate24Path=true := by decide +kernel

def empty (_ z : Nat) := decide (z%128≠0x23)
theorem short (w : Input) :
    w=key ∨ w=alternate ∨ ∀i : Fin 13,Canal.inspect empty i.val 10 (changed w)=true := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem transient (a : Pulse x (b+41)) (h : w≠key) (g : w≠alternate) (l : t<13) :
    ¬Signature (run (assign b w (run x 24)) t) b := by
  have v := ((short w).resolve_left h).resolve_left g ⟨t,l⟩
  obtain ⟨_,z,f,r⟩ := Canal.inspected v b
  rw [empty,decide_eq_true_eq] at f
  have m := (applied a w).move t
  rw [r] at m
  refine reject (n:=7) (z:=z) ?_ (by decide) f
  intro i u
  rw [←m _ (by omega),Canal.upper]

theorem after (a : Pulse x (b+41)) (h : w≠key) (g : w≠alternate) :
    Mute (run (assign b w (run x 24)) 13) b := by
  have v := ((check w).resolve_left h).resolve_left g
  obtain ⟨_,z,f,r⟩ := Canal.inspected v b
  rw [Canal.sleeps,decide_eq_true_eq] at f
  have m := (applied a w).move 13
  rw [r] at m
  apply safe (p:=10+13)
  refine ⟨(m.trim (by omega)).copy (Canal.lower _ _ _),z%2048,f,?_⟩
  intro i l
  change (z%2^11).testBit i=_
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,←m _ (by omega),Canal.upper]

theorem mute (a : Pulse x (b+41)) (h : w≠key) :
    Mute (assign b w (run x 24)) b := by
  by_cases g : w=alternate
  · subst w
    have m := applied a alternate
    exact safeTable ((m.trim (by omega)).copy (Canal.lower _ _ _))
      (supplied (v:=32) m (by rw [show gate24.width=47 from rfl];omega)
        (by decide) (by decide +kernel)) covered clear
  intro i
  by_cases l : i<13
  · exact transient a h g l
  rw [show i=13+(i-13) by omega,run_add]
  exact after a h g _

end Rule30.ForwardLoom.Rondo
