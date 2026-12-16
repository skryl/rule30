import Rule30.QueueDialCollisionReport

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
set_option Elab.async false
variable (s : Wire) (b : Bool)

/-! A two-cell read aperture along the zero corridor.  Its left cell
is one site west of the original Collision signal. -/
def lead (t : Nat) := s.tip-1-↑t
def road (t : Nat) := run (s.board false) t
def Holds (t : Nat) (x : Row) :=
  (∀i<s.lead t,x i=s.road t i) ∧ (x (s.lead t) || x (s.lead t+1))=b

theorem bed (t : Nat) (h : t<s.span) :
    s.road t (s.tip-2*↑s.span+↑t)=true ∧
    ∀i, s.tip-2*↑s.span+↑t<i → i<s.tip-↑t → s.road t i=false := by
  obtain ⟨_,a,z⟩ := Copper.Dart.passage (s.launch false) t (by omega)
  constructor
  · rw [road,board,Copper.translate,
      show -s.tip+(s.tip-2*↑s.span+↑t)=0-↑(2*s.span:Nat)+↑t by omega]
    exact a
  intro i l r
  rw [road,board,Copper.translate]
  exact z _ (by omega) (by omega)

theorem emptyFront (t : Nat) (h : t<s.span) :
    s.road t (s.lead t)=false ∧ s.road t (s.lead t+1)=false := by
  constructor
  · exact (s.bed t h).2 _ (by unfold lead;omega) (by unfold lead;omega)
  rw [road,←s.installed,←run_add,show s.lead t+1=s.tip-↑t by unfold lead;omega]
  exact s.path false t h

theorem forward {t : Nat} {x : Row} (h : t+1<s.span) (a : s.Holds b t x) :
    s.Holds b (t+1) (Rule30.step x) ∧
    Rule30.step x (s.lead (t+1))=x (s.lead t) ∧
    Rule30.step x (s.lead (t+1)+1)=b := by
  have e : s.lead (t+1)=s.lead t-1 := by unfold lead;omega
  have w : ∀i<s.lead (t+1),Rule30.step x i=s.road (t+1) i := by
    intro i hi
    rw [road,run,Rule30.step,Rule30.step,a.1 _ (by omega),a.1 _ (by omega),a.1 _ (by omega)]
    rfl
  have g (j : Int) (l : s.lead t-2≤j) (r : j<s.lead t) : x j=false := by
    rw [a.1 _ r]
    exact (s.bed t (by omega)).2 _ (by unfold lead at *;omega) (by unfold lead at *;omega)
  have u : Rule30.step x (s.lead (t+1))=x (s.lead t) := by
    rw [e,Rule30.step,g _ (by omega) (by omega),g _ (by omega) (by omega),Int.sub_add_cancel]
    simp [localRule]
  have v : Rule30.step x (s.lead (t+1)+1)=b := by
    rw [e,Int.sub_add_cancel,Rule30.step,g _ (by omega) (by omega),localRule,a.2]
    simp
  refine ⟨⟨w,?_⟩,u,v⟩
  rw [u,v,←a.2]
  cases x (s.lead t) <;> simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
