import Rule30.QueueDialDuskCycle

/-! Induct on all real commands. The only new persistent control is a finite phase for each width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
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

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem advanced (live : flow p w n≠[]) (t h r j : Nat) :
    move (stream p w) (stamp p w n) (front w n) (rear p w n) (n%3) (index p w n)
        (p.rules (Cursor.slot p n)) t h r j ↔
    t=stamp p w (n+1) ∧ h=front w (n+1) ∧ r=rear p w (n+1) ∧ j=index p w (n+1) := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  have m : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  constructor
  · rintro ⟨_,k,c,u,d,l,a,g,z,f,j'⟩
    obtain ⟨e,rfl⟩ := (found p w n b v y ..).mp l
    rw [e,restores,short,measured] at a
    rw [e,restores] at g
    rw [e,transition,a] at z
    obtain ⟨q,s⟩ := (timing p w n c v y ..).mp g
    rw [mark,Nat.add_assoc,q] at z
    exact ⟨z,f.trans (larger ..),s,j'.trans (slots _ _ _ c v y)⟩
  rintro ⟨a,h',r',j'⟩
  let s := veil (mask w) (index p w n) (if b then p.rules (Cursor.slot p n) else [])
  obtain ⟨d,r₀,g⟩ : ∃d r₀,push (rear p w n) s d r₀ := by
    unfold rear;exact ⟨_,_,(Gauge.pushed ..).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨e,q⟩ := (timing p w n b v y ..).mp g
  refine ⟨m,_,b,_,d,(found p w n b v y ..).mpr ⟨rfl,rfl⟩,(measured ..).mpr rfl,?_,?_,h'.trans (larger ..).symm,j'.trans (slots _ _ _ b v y).symm⟩
  · rw [restores,r',←q];exact g
  rw [transition,restores,short,mark,Nat.add_assoc,e];exact a



def path (p : CTS.Program) (x : Nat → Bool) (z scale : Nat) (v : Word) :
    Nat → Nat → Nat → Nat → Nat → Prop
  | 0,t,h,r,j => boot z scale v t h r ∧ j=v.length%3
  | n+1,t,h,r,j =>
    ∃u i k q,path p x z scale v n u i k q ∧ move x u i k (n%3) q (p.rules (Cursor.slot p n)) t h r j

def reached := path p (stream p w) (pad p w) (scale w) (veil (mask w) 0 w) n

def observed (k : Nat) (b : Bool) :=
  ∃t h r j,reached p w n t h r j ∧ h≠r ∧ test (stream p w) t h (n%3) k b

theorem route (t h r j : Nat) (ready : ∀i<n,flow p w i≠[]) :
    reached p w n t h r j ↔ t=stamp p w n ∧ h=front w n ∧ r=rear p w n ∧ j=index p w n := by
  unfold reached
  induction n generalizing t h r j with
  | zero =>
    rw [path,setup,length,index,Nat.zero_add,show flow p w 0=w from rfl]
    exact (and_assoc.trans (and_congr_right fun _ => and_assoc))
  | succ n ih =>
    have old := fun i (l : i<n) => ready i (by omega)
    rw [path,←advanced p w n (ready n (by omega))]
    constructor
    · rintro ⟨u,i,k,q,g,f⟩
      obtain ⟨a,b,c,d⟩ := (ih _ _ _ _ old).mp g
      rwa [a,b,c,d] at f
    exact fun f => ⟨_,_,_,_,(ih _ _ _ _ old).mpr ⟨rfl,rfl,rfl,rfl⟩,f⟩

theorem result (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    observed p w n k c ↔ k=skips w n ∧ c=b := by
  have live : flow p w n≠[] := by rw [y];simp
  have old := fun j (u : j<n) => Gauge.prior _ _ _ live j (by omega)
  have g : front w n≠rear p w n := (Gauge.distinct ..).mpr live
  rw [←found p w n b v y]
  constructor
  · rintro ⟨t,h,r,j,a,_,f⟩
    obtain ⟨x,z,_⟩ := (route p w _ _ _ _ _ old).mp a
    rwa [x,z] at f
  exact fun f => ⟨_,_,_,_,(route p w _ _ _ _ _ old).mpr ⟨rfl,rfl,rfl,rfl⟩,g,f⟩

theorem heard (l : flow p w n≠[]) :
    (∃k,observed p w n k true) ↔ (flow p w n).head?=some true := by
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases y : flow p w n with
    | nil => exact False.elim (l y)
    | cons b v => exact ⟨b,v,rfl⟩
  simp [result p w n b v e,e,eq_comm]


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
