import Rule30.CompassQueueFlareDriftMeetPair

/-! An exact delay line with a three-tick receiver. Each station
detects the arrival locally at a whole 1716-tick multiple. -/
namespace Rule30.QueueVeto.FuseLine
open Rotor.Front.Pair.Compass.Queue.Flare
open Drift.Meet (Sent selected pos station basePos incoming mask)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (slide slideRun slideWord)
open Mill.Socket (bare)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option maxRecDepth 4096
set_option Elab.async false

def place (r : Nat) : Int := 600-858*↑r
def duration (n : Nat) := 1716*n

def pulse (x : Row) (i : Int) (t : Nat) : Prop :=
  2≤t ∧ run x (t-2) i=false ∧ run x (t-1) i=true ∧ run x t i=false
def First (x : Row) (i : Int) (t : Nat) : Prop :=
  pulse x i t ∧ ∀u<t,¬pulse x i u

variable {x : Row} {p t : Nat}

theorem approach (g : Sent x p) (l : 0<p) (r : Nat) :
    Contact (slide (run x (duration (p+r)-19)) (place r-2)) false := by
  have h := g.leaves.flight (66*(p+r)-2)
  rw [←run_add,show 33+26*(66*(p+r)-2)=duration (p+r)-19 by unfold duration;omega,
    show Mill.base (station p)-13*↑(66*(p+r)-2:Nat)=9+(place r-2) by
      unfold Mill.base station place;omega,
    decide_eq_false (by omega : (66*(p+r)-2)%2≠1),Bool.false_xor] at h
  apply Cut.contact (b:=false)
  rw [Cut.PulseAt,slideWord]
  refine ⟨?_,h.2⟩
  intro j b
  rw [slide,h.1 _ (by omega)]
  congr 1;omega

theorem quietUntil (g : Sent x p) (r : Nat) (h : t+5<duration (p+r)) :
    run x t (place r)=run bare t (place r) := by
  by_cases b : t<33
  · exact g.unchanged (by unfold place pos duration at *;omega)
  obtain ⟨y,f,rfl⟩ := g
  have z := f.flight (z:=false) (a:=false) (b:=true) (c:=false) (by decide) (t-33)
  rw [Mill.Socket.change,if_neg (by decide),←run_add,show 15+(18+(t-33))=t by omega] at z
  rw [z.1 _ (by unfold center site station place duration at *;omega),Mill.Socket.orbit]
  exact same (by unfold phase center site station;omega)

theorem background (r t : Nat) : run bare t (place r)=bit (638+39*↑(t%11:Nat)) := by
  rw [Mill.Socket.orbit]
  exact same (by unfold place;omega)

private theorem absent : ∀i : Fin 11,
    ¬(bit (638+39*↑i.val)=false ∧ bit (638+39*↑((i.val+1)%11:Nat))=true ∧
      bit (638+39*↑((i.val+2)%11:Nat))=false) := by decide +kernel

theorem quiet (r t : Nat) : ¬pulse bare (place r) t := by
  rintro ⟨l,a,b,c⟩
  rw [background] at a b c
  apply absent ⟨(t-2)%11,by omega⟩
  dsimp only
  rw [show ((t-2)%11+1)%11=(t-1)%11 by omega,show ((t-2)%11+2)%11=t%11 by omega]
  exact ⟨a,b,c⟩

end Rule30.QueueVeto.FuseLine
