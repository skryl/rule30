import Rule30.GridRevisitOdometer

/-!
At phase 7 rays −5 through −3 contain the low three digits in order,
with the least significant bit complemented.
The same five-ray strip updates for any choice of farther western data.
-/
namespace Rule30.Grid.Revisit.Meter
open HiddenTile
open Ruler (frame)
open Buffer (idlePair)

abbrev Low := Fin 8

def high (v : Low) := v.val.testBit 2
def middle (v : Low) := v.val.testBit 1
def last (v : Low) := v.val.testBit 0
def early (v : Low) := high v ^^ (middle v && !last v)
def code (v : Low) := (early v).toNat+2*(middle v).toNat+4*(last v).toNat

def low (n : Nat) : Low := ⟨n%8,by omega⟩
def carry (v : Low) := low (v.val+1)

def layer (v : Low) : Nat → Nat
  | 0 => code v
  | t+1 => tick (2^5*idlePair t+layer v t)%2^5

theorem width (v : Low) (t : Nat) : layer v t<2^5 := by
  cases t with
  | zero => exact (by decide : ∀v : Low,code v<2^5) v
  | succ t =>
    rw [layer]
    exact Nat.mod_lt _ (by decide)

theorem cycle (v : Low) : layer v 17=code (carry v) := by decide +revert +kernel

variable {x : Row} {d a t : Nat} {v : Low}

theorem advance (h : Strip x (-5) 5 (code v))
    (p : ∀r,r<t → Strip (frame x r) 0 2 (idlePair r)) :
    Strip (frame x t) (-5) 5 (layer v t) := by
  induction t with
  | zero => rw [Ruler.origin,layer];exact h
  | succ t ih =>
    have f := ih (fun r l => p r (by omega))
    have m := Pace.join (j:=0) f (p t (by omega)) (width v t)
    exact m.next.trim (by decide) rfl

theorem stored (a : Nat) : Strip (atBeat a) (-5) 5 (code (low a)) := by
  induction a with
  | zero =>
    intro i hi
    rw [atBeat,Nat.mul_zero,Ruler.origin,base,if_pos (by omega)]
    exact (by decide : ∀j : Fin 5,false=(code (low 0)).testBit j.val) ⟨i,hi⟩
  | succ a ih =>
    have p (r : Nat) (_ : r<17) : Strip (frame (atBeat a) r) 0 2 (idlePair r) := by
      rw [atBeat,←Ruler.add]
      have g := pair (17*a+r)
      unfold idlePair clock at g ⊢
      rwa [show (17*a+r)%17=r%17 by omega] at g
    have g := advance ih p
    have e : carry (low a)=low (a+1) := by
      apply Fin.ext
      change (a%8+1)%8=(a+1)%8
      omega
    rw [cycle,e,atBeat,←Ruler.add,←Nat.mul_succ] at g
    exact g

theorem Ready.lowBits (h : Ready x a d) {n : Nat} (l : n≤d) :
    Strip (frame x (17*n)) (-5) 5 (code (low (a+n))) := by
  intro i hi
  rw [h.beat l _ (by omega)]
  exact stored _ i hi

theorem physical (h : Strip x (-5) 5 (layer v 7)) :
    x (-5)=high v ∧ x (-4)=middle v ∧ x (-3)=(!last v) ∧
    x (-2)=true ∧ x (-1)=true := by
  have q := (by decide : ∀v : Low,
    (layer v 7).testBit 0=high v ∧ (layer v 7).testBit 1=middle v ∧
    (layer v 7).testBit 2=(!last v) ∧ (layer v 7).testBit 3=true ∧
    (layer v 7).testBit 4=true) v
  exact ⟨(h 0 (by decide)).trans q.1,(h 1 (by decide)).trans q.2.1,
    (h 2 (by decide)).trans q.2.2.1,(h 3 (by decide)).trans q.2.2.2.1,
    (h 4 (by decide)).trans q.2.2.2.2⟩

end Rule30.Grid.Revisit.Meter
