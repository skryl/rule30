import Rule30.WatchHeadFuseAlarm

/-!
A smaller nine-site alarm. Its full output factors through the
physical result of the second tick and U. The three-tile check
keeps the six additional lower rays at every later slot.
-/
namespace Rule30.HeadFuse
open Packet Ruler Plan.Packed
open Quad.Glider (after)

def port : Nat := 0x1a8
def report (u b : Bool) :=
  if u then if b then port else 0x1c7 else if b then 0x170 else 0x13c

def tag := List.ofFn fun k : Fin 9 => port.testBit k.val
def sensor : Detector := ⟨-6,tag,by simp [tag]⟩
def signal : Cook.Marker := ⟨.space,tag,by simp [tag]⟩

def three (a b c : Pair) := join 1 480 (join 1 240 (tile a) (tile b)) (tile c)

theorem tagBits : tag=[false,false,false,true,false,true,false,true,true] := by decide +kernel

theorem detects (x : Row) : sensor.fires x ↔ Has x (-6) 9 port := by
  constructor
  · intro h k a
    have e := h ⟨k,by simp [sensor,tag,a]⟩
    simpa only [sensor,tag,List.get_eq_getElem,List.getElem_ofFn] using e.symm
  intro h k
  have e := h k.val (by simpa [sensor,tag] using k.isLt)
  simpa only [sensor,tag,List.get_eq_getElem,List.getElem_ofFn] using e.symm

theorem visible (x : Row) (t : Nat) (j : Int) :
    signal.present x t j ↔ Has (frame x t) (j-↑t) 9 port := by
  rw [signal,Cook.Marker.space]
  constructor
  · intro h k a
    have e := h ⟨k,by simp [tag,a]⟩
    simpa only [tag,List.get_eq_getElem,List.getElem_ofFn,frame,
      show j-↑t+↑k+↑t=j+↑k by omega] using e.symm
  intro h k
  have e := h k.val (by simpa [tag] using k.isLt)
  simpa only [tag,List.get_eq_getElem,List.getElem_ofFn,frame,
    show j-↑t+↑k.val+↑t=j+↑k.val by omega] using e.symm

set_option maxHeartbeats 3000000 in
theorem tripleCheck (a b c : Pair) (g : b.high=false) (l : c.high=false) :
    agree 38 (evolve (three a b c) 240 >>> 202) (tile a >>> 202)=true := by
  obtain ⟨d,u⟩ := a
  obtain ⟨e,v⟩ := b
  obtain ⟨f,w⟩ := c
  decide +revert +kernel

set_option maxHeartbeats 2000000 in
theorem portBlank (b : Pair) (t : Fin 15) : mask port (evolve (seed b) t.val) 9=0 := by
  cases b;decide +revert +kernel

theorem portClean (p : Track) (t : Nat) (l : t<15) (j : Int) :
    ¬Has (frame (row p) t) j 9 port := by
  intro h
  have a := after (cone p (slot j)) t (m:=254) (by omega)
  have b := indexBound j
  have m := matched port (evolve (seed (p (slot j))) t) 9 (index j) b
    (fun k r => by
      rw [a _ (by omega),h _ r,
        show base (slot j)+↑(index j+k:Nat)=j+↑k by have := split j;omega])
  rw [portBlank (p (slot j)) ⟨t,l⟩] at m
  simp at m

theorem across (p : Track) (i : Int) :
    Has (row p) (base i) 720 (three (p i) (p (i-1)) (p (i-2))) := by
  have h := has p (i-1)
  have g := has p (i-2)
  rw [show base (i-1)=base i+↑(240:Nat) by unfold base;omega] at h
  rw [show base (i-2)=base i+↑(240+240:Nat) by unfold base;omega] at g
  exact ((has p i).append h).append g

theorem wide (p : Track) (i : Int) (h : Ready p i) (j : Int) (a : ray i-6≤j) :
    frame (row p) 240 j=row p j := by
  by_cases b : ray i≤j
  · simpa only [show 30*8+0=240 by decide,origin] using repeated _ _ h 8 0 j b
  have r := after (across p i) 240 (m:=240) (by decide)
  have k : Has (frame (row p) 240) (base i+202) 38
      (evolve (three (p i) (p (i-1)) (p (i-2))) 240 >>> 202) := by
    intro n l
    rw [Nat.testBit_shiftRight,r _ (by omega),
      show base i+↑(202+n:Nat)=base i+202+↑n by omega]
  have c := k.replace (Nat.le_refl _) (tripleCheck _ _ _ (h _ (by omega)) (h _ (by omega)))
  let n := (j-(base i+202)).toNat
  have u : n<38 := by unfold n base;unfold ray at *;omega
  have e := c n u
  rw [Nat.testBit_shiftRight,has _ _ _ (by omega),
    show base i+↑(202+n:Nat)=j by unfold n base;unfold ray at *;omega,
    show base i+202+↑n=j by unfold n base;unfold ray at *;omega] at e
  exact e.symm

theorem station (p : Track) (n : Nat) (h : Ready p n) (t : Nat)
    (j : Int) (a : ray n-6≤j) :
    frame (row p) (240*n+t) j=frame (row p) t j :=
  stretch (wide p n h) n t j a

end Rule30.HeadFuse
