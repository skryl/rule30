import Rule30.QueueDialMirrorSearch

/-! A marked comparison chooses the actual rule. The following block starts with a mask sample only for transporting the queue phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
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

def boot (z h₀ : Nat) (v : Word) (t h r : Nat) :=
  ∃u,Gauge.boot h₀ v u h r ∧ t=block z 1+u

def move (x : Nat → Bool) (t h r : Nat) (rule : Word) (t' h' r' : Nat) :=
  h≠r ∧ ∃k b u d,test x t h k b ∧
    let m := marker x (next t k)
    laps h (10-2*(b ^^ m).toNat) u ∧
    push r (hide m (if b then rule else [])) d r' ∧ t'=hop (next t k)+(u+d) ∧ h'=grow h

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem setup (t h r : Nat) :
    boot (pad p w) (scale w) (hide (mask w) w) t h r ↔
      t=stamp p w 0 ∧ h=front w 0 ∧ r=rear p w 0 := by
  have f (u : Nat) : Gauge.boot (scale w) (hide (mask w) w) u h r ↔
      u=age p w 0 ∧ h=front w 0 ∧ r=rear p w 0 := by
    rw [scale,Gauge.loaded,extent];rfl
  constructor
  · rintro ⟨u,g,z⟩
    obtain ⟨rfl,rfl,rfl⟩ := (f u).mp g
    exact ⟨z,rfl,rfl⟩
  rintro ⟨a,rfl,rfl⟩
  exact ⟨_,(f _).mpr ⟨rfl,rfl,rfl⟩,a⟩

theorem transition :
    hop (next (stamp p w n) (skips w n))=mark p w n (entry w (n+1)) := by
  rw [arrived,carry _ _ _ _ (Nat.lt_of_lt_of_le (deep ..) (ahead ..)),entry]

theorem rises : rank w (n+1)=rank w n+3 := by unfold rank;omega

theorem larger : grow (front w n)=front w (n+1) := by
  rw [Gauge.growth,front,front,rises,Nat.pow_add _ _ 3]

theorem timing (b : Bool) (v : Word) (y : flow p w n=b::v) (d r : Nat) :
    push (rear p w n) (hide (mask w) (if b then p.rules (Cursor.slot p n) else [])) d r ↔
    age p w n+(front w n*(10-2*(b ^^ mask w).toNat)+d)=age p w (n+1) ∧ r=rear p w (n+1) := by
  let m := mask w
  let c := b ^^ m
  let u := hide m v
  let s := production p (3*n) b
  have f : rear p w n=2^(rank w n+3+3*u.length) := by
    rw [rear,y,List.length_cons,show u.length=v.length from extent m v]
    congr 1;omega
  have g : age p w n+front w n*(10-2*c.toNat)=release (rank w n+3) u := by
    rw [age,y];exact Gauge.gap _ _ _
  have e : flow p w (n+1)=v++s := ForwardLoom.Spur.Walker.symbols p w n b v y
  have k : hide m (v++s)=u++hide m s := List.map_append
  rw [Cursor.position,f,←Nat.add_assoc,g,age,rear,e,rises,k]
  have a := Gauge.extended (rank w n+3) u (hide m s) d r
  rw [←k,extent m (v++s)] at a
  rw [←k]
  exact a

theorem advanced (live : flow p w n≠[]) (t h r : Nat) :
    move (stream p w) (stamp p w n) (front w n) (rear p w n)
        (p.rules (Cursor.slot p n)) t h r ↔
    t=stamp p w (n+1) ∧ h=front w (n+1) ∧ r=rear p w (n+1) := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  have m : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  constructor
  · rintro ⟨_,k,c,u,d,l,a,g,z,f⟩
    obtain ⟨e,rfl⟩ := (found p w n b v y ..).mp l
    rw [e,restores,measured] at a
    rw [e,restores] at g
    rw [e,transition,a] at z
    obtain ⟨q,s⟩ := (timing p w n c v y ..).mp g
    rw [mark,Nat.add_assoc,q] at z
    exact ⟨z,f.trans (larger ..),s⟩
  rintro ⟨a,h',r'⟩
  let s := hide (mask w) (if b then p.rules (Cursor.slot p n) else [])
  obtain ⟨d,r₀,g⟩ : ∃d r₀,push (rear p w n) s d r₀ := by
    unfold rear;exact ⟨_,_,(Gauge.pushed ..).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨e,q⟩ := (timing p w n b v y ..).mp g
  refine ⟨m,_,b,_,d,(found p w n b v y ..).mpr ⟨rfl,rfl⟩,(measured ..).mpr rfl,?_,?_,h'.trans (larger ..).symm⟩
  · rw [restores,r',←q];exact g
  rw [transition,restores,mark,Nat.add_assoc,e];exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
