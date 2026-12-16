import Rule30.CopperGuardBatchCarrier
import Rule30.CouplerCopyPulse
/-!
Each earlier packet is a full generated 0110, with both fresh
writes present. All are present even in the veto comparison.
Only the later scheduled contact has a full Canal trajectory.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

def slot (s j k : Nat) := 4*(head s j+k)
def tailFlags (j k : Nat) := Siren.render (Siren.train (3*j+k))
def T (s n : Nat) := (socket s n).tick
def top (s n : Nat) : Int := 41*↑(T s n+1:Nat)

variable (s n j : Nat)

theorem copied (k : Nat) :
    let i := slot s j k
    let v := tailFlags j k
    (current s n j false i).tape=Siren.flag++v ∧
    (current s n j false (i+1)).tape=true::true::false::v ∧
    (current s n j false (i+2)).tape=true::false::(v++Siren.flag) ∧
    (current s n j false (i+3)).tape=false::(v++Siren.flag++Siren.flag) := by
  have e := train s n j k
  rw [show writes j+k=3*j+k+1 by unfold writes;omega,Siren.more] at e
  dsimp only [slot]
  rw [shift,shift,shift,e,Siren.pulse,Siren.duplicate,Siren.twice]
  refine ⟨rfl,rfl,rfl,?_⟩
  change false::Siren.render (Siren.train (3*j+k)++[none,none])=_
  rw [Siren.join,List.append_assoc]
  rfl

theorem mounted (b : Bool) :
    Coupler.Panel (scene s n j b) (top s n) := by
  have g : Coupler.Panel _ _ := fit s n (input s n j b)
  have z := (socket s n).place
  rw [Socket.origin,links] at z
  rw [scene,installed,startRow]
  constructor
  · intro i
    rw [Copper.translate,show (socket s n).station+(top s n-↑i)=(socket s n).port-↑i
      by unfold top T;omega]
    exact g.1 i
  intro i l
  rw [Copper.translate,show (socket s n).station+(top s n+1+↑i)=(socket s n).port+1+↑i
    by unfold top T;omega]
  exact g.2 _ l

variable (h : j≤s)
include h

theorem route (b : Bool) (t : Nat) (p : Int) :
    Canal.Pulse (run (initialRow s n j b) t) p ↔ b=false ∧
      ∃ m : Nat, t=T s n+(72+129*m) ∧ p=top s n-41*↑m := by
  have e : (socket s n).origin=top s n+31 := by
    rw [Socket.origin,links,top,T];omega
  have f : Coupler.Panel (run (initialRow s n j b) (T s n)) (top s n) := mounted s n j b
  rw [Coupler.Copy.complete f,←e]
  exact and_congr (iff_of_eq (congrArg (·=false) (capture s n j b h))) Iff.rfl

theorem missed (k : Nat) (a : k<skips s n j) :
    let i := slot s j k
    let v := tailFlags j k
    let g := fun x => gauge s n j false x 0
    reads s n j false i (Siren.flag++v) ∧
    reads s n j false (i+2) (true::false::(v++Siren.flag)) ∧
    reads s n j false (i+3) (false::(v++Siren.flag++Siren.flag)) ∧
    [g i,g (i+1),g (i+2),g (i+3)]=Siren.flag ∧
    tick s n j false (i+3)<T s n ∧
    ∀ t≤tick s n j false (i+3),
      ¬Watched.alarm.fires (run (initialRow s n j false) t) ∧
      (∀ p, ¬Canal.Pulse (run (initialRow s n j false) t) p) ∧
      edited s n j false t=run (initialRow s n j false) t := by
  have l : slot s j k+3<rank s n := by
    have := (timing s n j h).1;unfold rank slot;omega
  have f := Nat.lt_of_lt_of_le (earlier s n j h false l) (during s n j h).1
  obtain ⟨u,v,w,z⟩ := copied s n j k
  dsimp only
  refine ⟨?_,?_,?_,?_,f,fun t g => ⟨silent _ _ _ h _ _ (by unfold Socket.due;omega),
    ?_,by simp only [edited,if_pos (show t<(socket s n).tick by omega)]⟩⟩
  · rw [←u];exact (advance s n j h false _).2.1
  · rw [←w];exact (advance s n j h false _).2.1
  · rw [←z];exact (advance s n j h false _).2.1
  · rw [raw _ _ _ h _ (slot s j k) (by omega) false (true::true::false::tailFlags j k) u,
      raw _ _ _ h _ _ (by omega) _ _ v,raw _ _ _ h _ _ (by omega) _ _ w,
      raw _ _ _ h _ _ (by omega) _ _ z]
    rfl
  intro p x
  obtain ⟨_,m,t',_⟩ := (route _ _ _ h _ _ _).mp x
  unfold T at t';omega

theorem sole (b : Bool) (t : Nat) :
    Canal.Pulse (run (initialRow s n j b) t) 0 ↔
      Halts CTS.next tag.marked (start s n j b) ∧ t=130*T s n+201 := by
  rw [route _ _ _ h,marked _ _ _ h,top]
  constructor
  · rintro ⟨e,m,u,v⟩
    exact ⟨e,by omega⟩
  rintro ⟨e,rfl⟩
  exact ⟨e,T s n+1,by omega,by omega⟩

end Rule30.Copper.GuardBatch
