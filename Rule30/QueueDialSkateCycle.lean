import Rule30.QueueDialSkateRange

/-! The first probe starts after four laps and the second after six. The decision is complete before the end of lap eight. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
open Gauge (laps measured push grow)

def read (h : Nat) (x : Row) (b : Bool) :=
  ∃u v,laps h 4 u ∧ laps h 2 v ∧ race v (frame x u) (frame x (u+v)) b

def pop (h : Nat) (x : Row) (b : Bool) (t : Nat) :=
  ∃u v d,laps h 4 u ∧ laps h 2 v ∧ race v (frame x u) (frame x (u+v)) b ∧
    laps h (if b then 2 else 4) d ∧ t=u+v+d

def move (h r : Nat) (x : Row) (rule : Word) (t h' r' : Nat) :=
  h≠r ∧ ∃b u d,pop h x b u ∧ push r (if b then rule else []) d r' ∧ t=u+d ∧ h'=grow h

theorem first (h : Nat) (x : Row) (b : Bool) :
    read h x b ↔ race (h*2) (frame x (h*4)) (frame x (h*6)) b := by
  have e : h*4+h*2=h*6 := by omega
  constructor
  · rintro ⟨u,v,g,l,d⟩
    rw [(measured ..).mp g,(measured ..).mp l,e] at d;exact d
  exact fun d => ⟨_,_,(measured ..).mpr rfl,(measured ..).mpr rfl,by rw [e];exact d⟩

theorem chosen (h : Nat) (x : Row) (b : Bool) (t : Nat) :
    pop h x b t ↔ read h x b ∧ t=h*(10-2*b.toNat) := by
  have e : h*4+h*2+h*(if b then 2 else 4)=h*(10-2*b.toNat) := by
    cases b <;> simp <;> omega
  rw [←e]
  constructor
  · rintro ⟨u,v,d,g,l,y,k,rfl⟩
    exact ⟨⟨u,v,g,l,y⟩,by rw [(measured ..).mp g,(measured ..).mp l,(measured ..).mp k]⟩
  rintro ⟨⟨u,v,g,l,y⟩,rfl⟩
  exact ⟨u,v,_,g,l,y,(measured ..).mpr rfl,by rw [(measured ..).mp g,(measured ..).mp l]⟩

theorem before (h s m t : Nat) (x : Row) (b : Bool) (g : pop h x b t) (l : m<2*(h*2)) :
    s+h*4+m/2<s+h*6 ∧ s+h*6+m/2<s+t := by
  have z := ((chosen ..).mp g).2
  have e : h*8≤t := by rw [z];cases b <;> simp <;> omega
  omega

open Gauge (front rear root age)

variable (p : CTS.Program) (w : Word) (n : Nat) (live : flow p w n≠[])
include live

theorem sameRead (c : Bool) :
    read (Gauge.front p w n) (frame (root p w) (age p w n)) c ↔
    Gauge.read (Gauge.front p w n) (frame (root p w) (age p w n)) c := by
  have g : w≠[] := Gauge.prior p w n live 0 (Nat.zero_le _)
  have f := Cursor.starts p w
  let j := Cursor.initial p w+3*n
  have r : Gauge.rank p w n=j+1 := by unfold j Gauge.rank;omega
  rw [Gauge.member,Gauge.front,age,r]
  cases y : flow p w n with
  | nil => exact False.elim (live y)
  | cons b v =>
    have e : Bearing.level p w≤j+1 := by unfold j;omega
    rw [Gauge.decision p w j e,first,Gong.relative (unitClock p w) rfl,Gong.relative (unitClock p w) rfl]
    exact order p w j e g b v c

theorem sameMove (rule : Word) (t h r : Nat) :
    move (Gauge.front p w n) (rear p w n) (frame (root p w) (age p w n)) rule t h r ↔
    Gauge.move (Gauge.front p w n) (rear p w n) (frame (root p w) (age p w n)) rule t h r := by
  simp only [move,Gauge.move,chosen,Gauge.chosen,sameRead p w n live]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
