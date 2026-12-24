import Rule30.QueueDialPinToneStep
import Rule30.QueueDialPinSize

/-! The alarm event at each scheduled visit is one positive raw cell. A second observation is needed only on the continuing branch. Startup uses solely the finite patch and the fixed table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def hit (p : CTS.Program) (x : Row) (k n t : Nat) :=
  (∃r,visits p x k n t r) ∧ run x t (↑t+clock.tap (3*n+2))=true

def stops (p : CTS.Program) (x : Row) := ∃k,size x k ∧ ∃n t,hit p x k n t

variable (p : CTS.Program) (w : Word)

theorem firstSite : clock.tap 2= -4 ∧ lead 0=2 := by decide

theorem opening (x : Row) (k t : Nat) :
    hit p x k 0 t ↔ t=2 ∧ run x 2 (-2)=true := by
  rw [hit,show 3*0+2=2 by rfl,firstSite.1]
  constructor
  · rintro ⟨⟨r,h⟩,g⟩
    have l : t+lead 0=4 := h.1
    rw [firstSite.2] at l
    have f : t=2 := by omega
    subst t
    exact ⟨rfl,g⟩
  rintro ⟨rfl,g⟩
  exact ⟨⟨_,by rw [visits,firstSite.2];exact ⟨rfl,rfl⟩⟩,g⟩

theorem exactHit (n t : Nat) :
    hit p (seed w) w.length n t ↔ report p (seed w) w.length n (t+lead (3*n)) := by
  constructor
  · rintro ⟨⟨r,f⟩,h⟩
    have y := (agrees p w n t r).mp f
    have a := (sound p w _ _ _ y).2.1
    refine ⟨⟨_,y⟩,(paired ..).mpr ?_⟩
    rw [physical a,(alarm a).mp h];rfl
  rintro ⟨⟨r,f⟩,h⟩
  have a := (sound p w _ _ _ f).2.1
  rw [paired,physical a,List.head?_eq_none_iff] at h
  exact ⟨⟨_,(agrees p w _ _ _).mpr f⟩,(alarm a).mpr h⟩

theorem singleHit {n m t s : Nat} (a : hit p (seed w) w.length n t)
    (b : hit p (seed w) w.length m s) : n=m ∧ t=s := by
  obtain ⟨rfl,h⟩ := unique p w ((exactHit ..).mp a) ((exactHit ..).mp b)
  exact ⟨rfl,Nat.add_right_cancel h⟩

theorem timed : stops p (seed w) ↔ halts p w := by
  constructor
  · rintro ⟨k,h,n,t,r⟩
    obtain rfl := (known ..).mp h
    exact ⟨_,_,(exactHit ..).mp r⟩
  rintro ⟨t,n,h⟩
  obtain ⟨r,q⟩ := h.1
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (ready q)
  rw [Nat.add_comm] at e
  subst t
  exact ⟨_,(known ..).mpr rfl,n,u,(exactHit ..).mpr h⟩

theorem empties : stops p (seed w) ↔ ∃n,flow p w n=[] :=
  (timed p w).trans (Pin.empties ..)

theorem compiled (a : Two.CM.Table) (s : Two.CM.State) :
    stops Penta.Fixed.source (seed (Penta.CM.input a s)) ↔ Two.CM.Terminates a s :=
  (timed ..).trans (fixed a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
