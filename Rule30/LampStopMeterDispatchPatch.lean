import Rule30.LampStopMeterDispatchRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

/-!
Verify that a proof-only alternate initial plate gives exactly one
changed cell on a later full row. The two-ray edges at every earlier
tick certify isolation from both arbitrary exterior continuations.
-/

namespace Field.Machine.Finite.Beacon.Dispatch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def override (g : Switches) (k w : Nat) : Switches := fun j => if j=k then w else g j
def site (e t r : Nat) : Int := ↑e+↑t-↑r
def set (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

namespace Patch

def image (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => Repeat.nextBits cold (image w t)

def view (x : Row) (e t : Nat) (i : Int) := Rule30.run x t (↑e+↑t-i)

def Match (x : Row) (e w : Nat) := ∀i : Nat,i<152 → view x e 0 i=w.testBit i

def Outside (x y : Row) (e t : Nat) :=
  ∀i : Int, i<2*↑t ∨ 152≤i → view x e t i=view y e t i

def Guard (w v t : Nat) := ∀i : Fin 2,
  (image w t).testBit (2*t+i.val)=(image v t).testBit (2*t+i.val) ∧
  (image w t).testBit (150+i.val)=(image v t).testBit (150+i.val)

structure One (w v t r : Nat) (b : Bool) : Prop where
  fits : 2*t≤r ∧ r<152
  guards : ∀i : Fin t,Guard w v i
  cells : ∀j : Fin 152,2*t≤j.val → (image v t).testBit j=
    if j.val=r then b else (image w t).testBit j

variable {x y : Row} {w v e t r : Nat} {b : Bool}

theorem next (x : Row) (e t : Nat) (i : Int) :
    view x e (t+1) i=(view x e t i ^^ (view x e t (i-1) || view x e t (i-2))) :=
  Cascade.update x e t i

theorem inside (h : Match x e w) (t i : Nat) (l : 2*t≤i) (u : i<152) :
    view x e t i=(image w t).testBit i := by
  induction t generalizing i with
  | zero => exact h i u
  | succ t ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm 2 i,next,show (↑(i+2:Nat):Int)-1=↑(i+1:Nat) by omega,
      show (↑(i+2:Nat):Int)-2=↑i by omega,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),image,←Repeat.next_ok,fill,push]

theorem step (a : Match x e w) (d : Match y e v)
    (h : Outside x y e t) (g : Guard w v t) : Outside x y e (t+1) := by
  have same (j : Int) (l : j<2*↑t+2 ∨ 150≤j) : view x e t j=view y e t j := by
    by_cases u : j<2*↑t ∨ 152≤j
    · exact h j u
    rw [←show (↑j.toNat:Int)=j by omega,inside a _ _ (by omega) (by omega),
      inside d _ _ (by omega) (by omega)]
    rcases l with l|l
    · let i : Fin 2 := ⟨j.toNat-2*t,by omega⟩
      rw [show j.toNat=2*t+i.val by dsimp only [i];omega]
      exact (g i).1
    · let i : Fin 2 := ⟨j.toNat-150,by omega⟩
      rw [show j.toNat=150+i.val by dsimp only [i];omega]
      exact (g i).2
  intro i l
  rw [next,next,same _ (by omega),same _ (by omega),same _ (by omega)]

theorem along (a : Match x e w) (d : Match y e v) (z : Outside x y e 0)
    (g : ∀i : Fin t,Guard w v i) : Outside x y e t := by
  induction t with
  | zero => exact z
  | succ t ih => exact step a d (ih fun i => g ⟨i,by omega⟩) (g ⟨t,by omega⟩)

theorem single (a : Match x e w) (d : Match y e v) (z : Outside x y e 0)
    (g : One w v t r b) :
    Rule30.run y t=set (Rule30.run x t) (site e t r) b := by
  have h := along a d z g.guards
  have f := g.fits
  funext j
  rw [set]
  let i : Int := ↑e+↑t-j
  by_cases u : i<2*↑t ∨ 152≤i
  · have s := h i u
    rw [view,view,show (↑e:Int)+↑t-i=j by unfold i;omega] at s
    rw [if_neg (by unfold i at *;unfold site;omega),s]
  have l : 2*t≤i.toNat := by omega
  have m : i.toNat<152 := by omega
  have p := inside a t i.toNat l m
  have q := inside d t i.toNat l m
  rw [view,show (↑e:Int)+↑t-↑i.toNat=j by unfold i at *;omega] at p q
  rw [q,p,g.cells ⟨i.toNat,m⟩ l]
  dsimp only
  split <;> split <;> first | rfl | unfold i site at *; omega

variable {L : Nat} (f : Program L) (g : Switches) (k : Nat)

theorem matchAt : Match (place f g) (edge L (k+1)) (g k) := by
  intro i l
  rw [view,Rule30.run,Int.natCast_zero,Int.add_zero,selector _ _ _ _ l]

theorem isolated (w : Nat) :
    Outside (place f g) (place f (override g k w)) (edge L (k+1)) 0 := by
  intro i l
  rw [view,view,Rule30.run,Rule30.run,Int.natCast_zero,Int.add_zero,place,place]
  split
  · rfl
  rename_i a
  let j := ((↑(edge L (k+1)):Int)-i-21).toNat
  change block (f (j/(152+L))) (g (j/(152+L))) (j%(152+L))=
    block _ (override g k w (j/(152+L))) (j%(152+L))
  by_cases h : j/(152+L)=k
  · have v := Nat.mod_add_div j (152+L)
    have m := Nat.mod_lt j (show 0<152+L by omega)
    rw [h] at v
    have e : j%(152+L)<L := by
      unfold j at *
      rw [Dispatch.next,edge] at a v m ⊢
      omega
    simp only [block,if_pos e]
    rfl
  simp [override,h,j]

theorem alter (h : One (g k) v t r b) :
    Rule30.run (place f (override g k v)) t=
      set (Rule30.run (place f g) t) (site (edge L (k+1)) t r) b := by
  have d := matchAt f (override g k v) k
  rw [override,if_pos rfl] at d
  exact single (matchAt f g k) d (isolated f g k v) h

end Patch
end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
