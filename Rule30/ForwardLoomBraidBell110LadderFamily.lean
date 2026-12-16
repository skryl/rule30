import Rule30.ForwardLoomBraidBell110LadderThird

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def source (n : Nat) (a : Bool) := mount n (sender a) 0 (by change (0:Int)≤51;decide)
  (by change 2%101≠0;decide)

theorem sharedSource (n : Nat) (a : Bool) : (source n a).x=install n (east a) := by
  rw [source,installed]
  funext i
  rw [install,install]
  split
  · rfl
  split
  · rfl
  rw [view,Int.zero_add,actual,seed,entry,if_neg (by omega),if_neg (by omega)]

theorem sameInput (n : Nat) (i : Int) : (source n true).x i≠(source n false).x i ↔ i=45 := by
  rw [sharedSource,sharedSource]
  by_cases l : i<0
  · rw [install,install];simp only [if_pos l]
    split <;> simp <;> omega
  rw [eastward _ _ _ (by omega),eastward _ _ _ (by omega)]
  have q := Link.oneCell i
  rw [seed,seed,entry,entry,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)] at q
  exact q

theorem loaded (n : Nat) (a : Bool) : Binary.Loaded (source n a) Refrain.program :=
  loadedBinary _ _ _ _ _ (loadedClock a)

theorem runTrain (n k : Nat) :
    let c := source n true
    let i := Binary.elapsed Refrain.program [true] (1+4*k)
    Binary.parse c 4 (c.row i) (1+4*k) (List.replicate (k+1) Siren.flag).flatten=true := by
  obtain ⟨_,q,_⟩ := Binary.move (loaded n true) rfl (Refrain.active (1+4*k+1))
  rw [show Flare.Focus.Path.state Refrain.program [true] (1+4*k)=Refrain.current true (1+4*k)
    from rfl,(Refrain.aligned k).1,Refrain.ready,Siren.rawTrain] at q
  exact q

theorem empty (n : Nat) :
    let c := source n false
    Binary.parse c 4 (c.row 3) 1 []=true ∧ (Refrain.current false 1).tape=[] := by
  have l : Flare.Focus.Path.live Refrain.program [false] 1 := by
    intro i u
    have : i=0 := by omega
    subst i
    exact List.cons_ne_nil _ _
  obtain ⟨_,e,f⟩ := Binary.reaches (c:=source n false) rfl l
  exact ⟨(Binary.parsed _ e f 1 []).mpr ⟨rfl,rfl⟩,rfl⟩

theorem witness (n : Nat) (a : Bool) :
    (∃t,alarm (source n a).x t) ↔ (if a then 1 else 2 : Nat)≤n := by
  rw [sharedSource]
  have g : Fires (board (east a)) (if a then 1 else 2) := by
    cases a
    · exact negative
    exact positive
  constructor
  · rintro ⟨t,q⟩
    by_cases b : (if a then 1 else 2 : Nat)≤n
    · exact b
    have u : Silent (board (east a)) (n+1) := fun j l => g.1 j (by omega)
    exact ((none u t).2 q).elim
  exact fun l => ⟨_,(first g l).2.1⟩

theorem exactly (n : Nat) :
    (∀a : Bool,(∃t,alarm (source n a).x t) ↔ Refrain.marked a) ↔ n=1 := by
  simp only [witness,Refrain.mark]
  constructor
  · intro g
    have a := (g true).mpr rfl
    have b : ¬2≤n := fun l => Bool.noConfusion ((g false).mp l)
    change 1≤n at a
    omega
  rintro rfl a
  cases a <;> decide

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
