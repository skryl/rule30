import Rule30.HiddenFollowRotorCellFlow
import Rule30.HiddenFollowRotorInput

/-!
One extra bit is carried by a choice of two equal-width encodings with
the same outgoing idle clock. The data does not affect the source side.
Both the data ray and the initially high write destination can be read
on every 34-tick return before the trigger.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Cell
open HiddenTile
open Ruler (frame)
open Gate (start station)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Pair (Bits Initial)

def machine (f g : Bits) (d : Bool) : Row := fun i =>
  if 0≤i ∧ i<837 then (slab d 24).testBit i.toNat else Gate.computer f g i

def Waiting (x : Row) (d : Bool) (t : Nat) :=
  Strip x 0 837 (slab d 24) ∧ Tap.Supply x 0 37 ∧
  ∀i,i<t → Border (frame x i) 837 (24+i)

def Active (x : Row) (d : Bool) (k : Nat) :=
  Waiting x d (start k) ∧ State.high.On (frame x (start k)) 837

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2600

theorem cycle (d : Bool) : ∀p : Fin 34,
    slab d p.val<2^837 ∧ eff (slab d p.val)=pair (p.val+13) ∧
    ∀q : Fin 4,eff q.val=pair p.val →
      tick (2^837*q.val+slab d p.val)%2^837=slab d (p.val+1) := by
  cases d <;> decide +kernel

theorem parts (d : Bool) (p : Nat) :
    slab d p<2^837 ∧ eff (slab d p)=pair (p+13) ∧
    ∀q : Fin 4,eff q.val=pair p →
      tick (2^837*q.val+slab d p)%2^837=slab d (p+1) := by
  have z := cycle d ⟨p%34,by omega⟩
  dsimp only [slab,pair] at z ⊢
  rwa [Nat.mod_mod,show (p%34+13)%34=(p+13)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at z

variable {x : Row} {k t : Nat} {f g : Bits} {d : Bool}

theorem east (f g : Bits) (d : Bool) (t : Nat) (i : Int) (l : 837≤i) :
    frame (machine f g d) t i=frame (Gate.computer f g) t i := by
  apply Ruler.same (a:=837) _ _ _ l
  intro j v
  rw [machine,if_neg (by omega)]

theorem held (d : Bool) (h : Gate.Quiet (Gate.computer f g) t) :
    Waiting (machine f g d) d t := by
  refine ⟨?_,fun n => (h.1.2 n).congr ?_,?_⟩
  · intro i l
    rw [machine,if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  · intro i l
    rw [machine,if_neg (by omega)]
  intro i l
  obtain ⟨q,e,u⟩ := h.2 i l
  refine ⟨q,?_,u⟩
  intro r b
  rw [east _ _ _ _ _ (by omega)]
  exact e r b

theorem active (d : Bool) (h : Initial f g k) : Active (machine f g d) d k := by
  refine ⟨held d (Gate.chosen h).quiet,?_⟩
  intro i l
  rw [east _ _ _ _ _ (by omega)]
  exact (Gate.chosen h).2.2.1 i l

theorem Waiting.clock (h : Waiting x d t) {i : Nat} (l : i≤t) :
    Strip (frame x i) 0 837 (slab d (24+i)) ∧ Tap.Supply (frame x i) 0 (37+i) := by
  have k (r : Nat) (v : r≤t) : Strip (frame x r) 0 837 (slab d (24+r)) := by
    induction r with
    | zero => rw [Ruler.origin];exact h.1
    | succ r ih =>
      obtain ⟨q,y,z⟩ := (h.2.2 r (by omega)).small
      have u := Pace.join (l:=837) (ih (by omega)) y (parts d (24+r)).1
      exact u.next.trim (by decide) ((parts d (24+r)).2.2 q z)
  refine ⟨k i l,h.2.1.wait ?_ rfl⟩
  intro n r
  refine ⟨slab d (24+n),fun a z => k n (by omega) a (by omega),?_⟩
  rw [(parts d (24+n)).2.1,show 24+n+13=37+n by omega]

theorem Waiting.silent (h : Waiting x d t) (b : Bool) : ¬Mark (run x t) station b := by
  exact dark (j:=0+↑t) (fun n => Gate.translate ((h.clock (Nat.le_refl _)).2 n))
    (by unfold station;omega)

theorem Waiting.hold (h : Waiting x d t) (n : Nat) (l : 33+34*n≤t) :
    frame x (33+34*n) 472=d ∧ frame x (6+34*n) 345=true := by
  have u := (h.clock l).1 472 (by decide)
  have v := (h.clock (i:=6+34*n) (by omega)).1 345 (by decide)
  rw [slab,show (24+(33+34*n))%34=23 by omega] at u
  rw [slab,show (24+(6+34*n))%34=30 by omega] at v
  exact ⟨u.trans (by cases d <;> decide +kernel),v.trans (by cases d <;> decide +kernel)⟩

theorem Active.arrive (h : Active x d k) :
    Dark x (start k) ∧ Entry (run x (start k)) k d := by
  obtain ⟨z,s⟩ := h.1.clock (Nat.le_refl _)
  have q : Strip (frame x (start k)) 0 837 (slab d 30) := by
    rwa [slab,show (24+start k)%34=30 by unfold start;omega] at z
  have g : Tap.Supply (frame x (start k)) 0 43 :=
    fun n => (s n).rephase (by unfold start;omega)
  have w : Strip (frame x (start k)) 0 886 (2^837*State.high.code+slab d 30) :=
    Pace.join (l:=837) q h.2 (parts d 30).1
  refine ⟨?_,Gate.Ready.physical (j:=-1194) ⟨Pace.join g.head w (Phase.parts true 43).1,g.tail⟩⟩
  intro i l b
  exact Waiting.silent (x:=x) (d:=d)
    ⟨h.1.1,h.1.2.1,fun r a => h.1.2.2 r (by omega)⟩ b

end Rule30.HiddenFollow.Phase.Rotor.Cell
