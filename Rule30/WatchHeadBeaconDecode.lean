import Rule30.WatchHeadBeaconEdge

/-!
A common left-edge coordinate gives the same effective clock
for payloads of every length. Thus equal lower half-lines at
any two ages imply equal payloads and equal ages.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fanout (observe)
open Counter (tap)
open Ruler (frame)

def age (L : Int) := (-L).toNat/2-1

theorem elapsed (z : Word) (s : Nat) : age (tip z (s+1))=half z.length+s := by
  unfold age tip gap
  omega

theorem view (z : Word) (x : Row) (s i : Nat) (l : i<z.length) :
    value z x (s+1) i=(observe z (age (tip z (s+1))))[i]'(by simpa using l) := by
  rw [input _ _ _ _ l]
  have g : observe z (age (tip z (s+1)))=observe z s := by
    rw [elapsed,←Fanout.compose,Fanout.return_word _ _ (aligned _)]
  simp only [g]

def window (x : Row) (L : Int) (n : Nat) := List.ofFn fun i : Fin n => x (L+↑(tap i.val))

def decode (x : Row) (L : Int) (n : Nat) := Fanout.decodeLeft (age L) (window x L n)

theorem decoded (z : Word) (x : Row) (s n : Nat) (a : n≤z.length) :
    decode (frame (mount z x) (s+1)) (tip z (s+1)) n=z.take n := by
  let L := tip z (s+1)
  have h : window (frame (mount z x) (s+1)) L n=(observe z (age L)).take n := by
    apply List.ext_getElem
    · simp [window];omega
    intro i hi _
    have l : i<n := by simpa [window] using hi
    rw [List.getElem_take]
    simp only [window,List.getElem_ofFn]
    exact view z x s i (by omega)
  rw [decode,h,narrow,Fanout.recoverLeft]

theorem belowTip (z : Word) (s : Nat) : tip z s< -4-2*(s:Int) := by
  have e := space z.length
  have l := Fanout.room z.length
  unfold tip
  omega

def limit (s t : Nat) : Int := -4-2*(↑(min s t):Int)

theorem locate {z v : Word} {x y : Row} {s t : Nat}
    (h : ∀ j≤limit s t,frame (mount z x) s j=frame (mount v y) t j) :
    tip z s=tip v t := by
  have a := edge z x s
  have b := edge v y t
  have e := belowTip z s
  have f := belowTip v t
  by_cases l : tip z s<tip v t
  · have g := h _ (by unfold limit;omega : tip z s≤limit s t)
    rw [a.1,b.2 _ l] at g
    contradiction
  by_cases l : tip v t<tip z s
  · have g := h _ (by unfold limit;omega : tip v t≤limit s t)
    rw [b.1,a.2 _ l] at g
    contradiction
  omega

theorem disjoint {c b : Bool} {u v : Word} {x y : Row} {s t : Nat}
    (h : ∀ j≤limit (s+1) (t+1),
      frame (mount (store c u) x) (s+1) j=frame (mount (store b v) y) (t+1) j) :
    c=b ∧ u=v ∧ s=t := by
  have e := locate h
  have g : c=b ∧ u=v := by
    apply exactPrefix (age (tip (store c u) (s+1)))
    intro i a d
    have f := view (store b v) y t i d
    simp only [←e] at f
    rw [←view _ x s _ a,←f,value,value,cell,cell,←e]
    exact h _ (by
      have := below _ (s+1) _ a
      unfold cell at this
      unfold limit;omega)
  obtain ⟨rfl,rfl⟩ := g
  exact ⟨rfl,rfl,by unfold tip at e;omega⟩

end Rule30.HeadBeacon
