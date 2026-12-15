import Rule30.DoubleTapeProbeBinary

/-! Finite counter words, with arbitrary lower material. The highest
digit can be toggled by a single-site edit, valid for all future
openings. The geometric input and every lower bit are unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def Band (x : Row) (k a n : Nat) :=
  ∃ y, Live y a n ∧ ∀ j≥tap k, x j=y j

def splice (x : Row) (b : Nat) : Row := fun j => if j<11 then age b j else x j
def install (a n k : Nat) (y : Row) : Row := fun j =>
  if tap k≤j then load a n j else y j

variable {x y : Row} {a n i k : Nat}

theorem Live.band (h : Live x a n) (k : Nat) : Band x k a n :=
  ⟨_,h,fun _ _ => rfl⟩

theorem Live.splice (h : Live x a n) (b : Nat) : Live (splice x b) b n := by
  have e : high (Counter.splice x b)=high x := by
    funext j
    rw [high,high]
    split
    · rfl
    rw [Counter.splice,if_neg (by omega)]
  refine ⟨⟨?_,e.symm ▸ h.stored.2⟩,?_⟩
  · intro j hj
    rw [Counter.splice,if_pos (by omega),age.east _ _ (by omega),seed,if_pos (by omega),
      show ((-2:Int)+↑j+2).toNat=j by omega]
  funext j
  rw [clearEast]
  split
  · exact if_pos (by omega)
  rw [age.east _ _ (by omega),seed,if_neg (by omega)]

theorem install.band (a n k : Nat) (y : Row) : Band (install a n k y) k a n :=
  ⟨_,load.live a n,fun _ lo => if_pos lo⟩

theorem Band.same (h : Band x k a n) (e : ∀ j≥tap k, y j=x j) : Band y k a n := by
  obtain ⟨z,v,g⟩ := h
  exact ⟨z,v,fun j lo => (e j lo).trans (g j lo)⟩

theorem Band.advance (h : Band x k a n) (le : i≤n) :
    Band (frame x (duration i)) k (a+i) (n-i) := by
  obtain ⟨y,v,g⟩ := h
  exact ⟨_,v.advance le,Ruler.same g _⟩

theorem Band.step (h : Band x k a (n+1)) : Band (frame x 64640) k (a+1) n :=
  h.advance (i:=1) (by omega)

theorem Band.stored (h : Band x k a n) : Stored x false n := by
  obtain ⟨y,v,g⟩ := h
  have lt := (tap.bounds k).2
  exact v.stored.same (fun _ lo => g _ (by omega))

theorem Band.tap (h : Band x k a n) : x (tap k)=mask k a := by
  obtain ⟨y,v,g⟩ := h
  have lt := (Counter.tap.bounds k).2
  exact (g _ (Int.le_refl _)).trans (v.west _ (by omega))

theorem Band.read (h : Band x k a n) : read x (k+1)=a%radix (k+1) := by
  obtain ⟨y,v,g⟩ := h
  exact (Counter.read.same g).trans (v.read _)

theorem Band.prefix (h : Band x k a n) : Counter.read x k=a%radix k := by
  obtain ⟨y,v,g⟩ := h
  have b := (Counter.tap.bounds k).2
  rw [Counter.read.local (g _ (by omega)) (g _ (by omega)) (g _ (by omega))
    (fun i hi => g _ (Int.le_of_lt (rays.earlier hi)))]
  exact v.read _

theorem Band.bit (h : Band x k a n) : digit x k=decide (a/radix k%2=1) := by
  obtain ⟨y,v,g⟩ := h
  have b : Band x k a n := ⟨y,v,g⟩
  rw [digit,raw,b.prefix,g _ (Int.le_refl _)]
  exact v.raw k

theorem Band.aligned (h : Band x k a n) (z : a%radix k=0) :
    x (Counter.tap k)=decide (a/radix k%2=1) := by
  obtain ⟨y,v,g⟩ := h
  exact (g _ (Int.le_refl _)).trans (v.aligned z)

theorem Band.edit (h : Band x k a n) :
    Band (flip x (Counter.tap k)) k (a+radix k) n := by
  obtain ⟨y,v,g⟩ := h
  refine ⟨_,v.splice (a+radix k),?_⟩
  intro j lo
  have lt := (Counter.tap.bounds k).2
  rw [flip,g _ lo,splice]
  by_cases t : j=Counter.tap k
  · subst j
    rw [if_pos rfl,if_pos (by omega),v.west _ (by omega),splash]
  rw [if_neg t]
  split
  · rw [v.west _ (by omega),(toggle a k).2 _ (by omega)]
  rfl

theorem Band.persist (h : Band x k a n) (le : i≤n) :
    let z := frame x (duration i)
    let y := frame (flip x (Counter.tap k)) (duration i)
    Band y k (a+radix k+i) (n-i) ∧ Counter.read y k=Counter.read z k ∧
    digit y k= !digit z k ∧ y (Counter.tap k)= !z (Counter.tap k) := by
  have q := h.edit.advance le
  have p := h.advance le
  have t : frame (flip x (Counter.tap k)) (duration i) (Counter.tap k)=
      !frame x (duration i) (Counter.tap k) := by
    rw [q.tap,p.tap,mask,mask,show a+radix k+i=a+i+radix k by omega,splash]
  have r : Counter.read (frame (flip x (Counter.tap k)) (duration i)) k=
      Counter.read (frame x (duration i)) k := by
    rw [q.prefix,p.prefix,show a+radix k+i=a+i+radix k by omega,Nat.add_mod_right]
  refine ⟨q,r,?_,t⟩
  dsimp only
  rw [digit,digit,raw,raw,r,t]
  exact (show ∀ v u : Bool, (!v ^^ u)= !(v ^^ u) by decide) _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
