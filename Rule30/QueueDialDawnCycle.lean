import Rule30.QueueDialDawnSweep

/-! Each choice controls the ordinary gauge updates. The two modulo-three counters and separate mask probe have disappeared. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def boot (z h₀ : Nat) (w : Word) (t h r : Nat) :=
  ∃u,Gauge.boot h₀ w u h r ∧ t=block z 69+u

def move (a : Shift) (x : Nat → Bool) (n t h r : Nat) (rule : Word) (t' h' r' : Nat) :=
  h≠r ∧ ∃k b u d,choice a x n t h k b ∧
    laps h (10-2*b.toNat) u ∧ push r (if b then rule else []) d r' ∧
    t'=hop (Glide.next t k)+(u+d) ∧ h'=grow h

variable (p : CTS.Program) (w : Word) (n : Nat) (g : mask w=false)
include g

theorem setup (t h r : Nat) :
    boot (pad p w) (scale w) w t h r ↔
      t=pulse p w 0 ∧ h=front w 0 ∧ r=rear p w 0 := by
  have f (u : Nat) : Gauge.boot (scale w) w u h r ↔
      u=age p w 0 ∧ h=front w 0 ∧ r=rear p w 0 := by
    rw [scale,Gauge.loaded,age,g,zeroVeil];rfl
  rw [boot,pulse,mark,first]
  constructor
  · rintro ⟨u,y,z⟩
    have q := (f u).mp y
    rw [q.1] at z
    exact ⟨z,q.2⟩
  rintro ⟨a,l⟩
  exact ⟨_,(f _).mpr ⟨rfl,l⟩,a⟩

theorem timing (b : Bool) (v : Word) (y : flow p w n=b::v) (d r : Nat) :
    push (rear p w n) (if b then p.rules (Cursor.slot p n) else []) d r ↔
    age p w n+(front w n*(10-2*b.toNat)+d)=age p w (n+1) ∧ r=rear p w (n+1) := by
  have h := Dusk.timing p w n b v y d r
  rw [g,zeroVeil,show part false n=false by simp [part],Bool.xor_false] at h
  exact h

theorem advanced (live : flow p w n≠[]) (a : Shift) (t h r : Nat) :
    move a (trace p w) n (pulse p w n) (front w n) (rear p w n) (p.rules (Cursor.slot p n)) t h r ↔
    t=pulse p w (n+1) ∧ h=front w (n+1) ∧ r=rear p w (n+1) := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  have m : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  constructor
  · rintro ⟨_,k,c,u,d,l,e,q,z,f⟩
    obtain ⟨o,rfl⟩ := (picked p w n b v g y a k c).mp l
    rw [o,shift,(Gauge.measured ..).mp e] at z
    obtain ⟨u',r'⟩ := (timing p w n g c v y ..).mp q
    rw [mark,Nat.add_assoc,u'] at z
    exact ⟨z,f.trans (larger ..),r'⟩
  rintro ⟨u,h',r'⟩
  let s := if b then p.rules (Cursor.slot p n) else []
  obtain ⟨d,r₀,q⟩ : ∃d r₀,push (rear p w n) s d r₀ := by
    unfold rear;exact ⟨_,_,(Gauge.pushed ..).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨e,y'⟩ := (timing p w n g b v y ..).mp q
  refine ⟨m,_,b,_,d,(picked p w n b v g y a ..).mpr ⟨rfl,rfl⟩,(Gauge.measured ..).mpr rfl,
    ?_,?_,h'.trans (larger ..).symm⟩
  · rw [r',←y'];exact q
  rw [shift,mark,Nat.add_assoc,e];exact u

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
