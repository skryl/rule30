import Rule30.TrackKilnBlock

/-!
Independent gates on a common row. Even records survive with pitch 136.
Odd records reach a literal eight-cell all-zero result. The next tape
can be read in its entirety using just regularly spaced slices.
-/
namespace Rule30.TrackKiln
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false
set_option maxHeartbeats 1500000

def site (i : Nat) : Int := 68*i
def allow (i : Nat) := decide (i%2=0)

def load (w : Word) (j : Int) : Bool :=
  let i := j.toNat/68
  if 0≤j ∧ i<w.length then
    ((raw (allow i) (w[i]?.getD false))[j.toNat%68]?).getD false
  else false

theorem finite (w : Word) (j : Int) (h : j<0 ∨ site w.length≤j) :
    load w j=false := by
  unfold site at h
  simp only [load,if_neg (by omega : ¬(0≤j ∧ j.toNat/68<w.length))]

/-- Only the two one-hot data cells in a slot can depend on the letter. -/
theorem layout (q a : Bool) (j : Nat) (l : j<68) :
    ((raw q a)[j]?).getD false=
      if j=44 then !a else if j=45 then a else ((raw q false)[j]?).getD false := by
  have h : ∀q a : Bool,∀j : Fin 68,((raw q a)[j.val]?).getD false=
      if j.val=44 then !a else if j.val=45 then a else ((raw q false)[j.val]?).getD false := by
    decide +kernel
  exact h q a ⟨j,l⟩

theorem difference (v w : Word) (l : v.length=w.length) (j : Int) :
    load v j≠load w j ↔ 0≤j ∧ j.toNat/68<w.length ∧
      (j.toNat%68=44 ∨ j.toNat%68=45) ∧ v[j.toNat/68]?≠w[j.toNat/68]? := by
  simp only [load,l]
  by_cases e : 0≤j ∧ j.toNat/68<w.length
  · rw [if_pos e,if_pos e,layout _ _ _ (by omega),layout _ (w[j.toNat/68]?.getD false) _ (by omega),
      List.getElem?_eq_getElem (by omega : j.toNat/68<v.length),
      List.getElem?_eq_getElem e.2]
    by_cases h : j.toNat%68=44
    · simp [h,e]
    by_cases g : j.toNat%68=45 <;> simp [h,g,e]
  rw [if_neg e,if_neg e]
  simp only [ne_eq,not_true_eq_false,false_iff];intro H;exact e ⟨H.1,H.2.1⟩

def Blocks (x : Row) (pitch n : Nat) (j : Int) (f : Bool → Word) (w : Word) :=
  ∀(i : Nat) a,w[i]?=some a → slice x (j+pitch*i) n=f a

def sample (x : Row) (pitch n : Nat) (j : Int) (len : Nat) : Word :=
  (List.range len).flatMap (fun i : Nat => slice x (j+pitch*i) n)

theorem Blocks.collect {x : Row} {pitch n : Nat} {j : Int} {f : Bool → Word} {w : Word}
    (h : Blocks x pitch n j f w) : sample x pitch n j w.length=w.flatMap f := by
  have e : (List.range w.length).map (fun i : Nat => slice x (j+pitch*i) n)=w.map f := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact h i _ (List.getElem?_eq_getElem (by simpa using hj))
  exact congrArg List.flatten e

variable {x : Row} {w : Word} {i : Nat} {a : Bool}

/-- A valid stage may have arbitrary background and space between slots. -/
def Input (x : Row) (w : Word) :=
  ∀i a,w[i]?=some a → slice x (site i) 68=raw (allow i) a
def Store (x : Row) (j : Int) (w : Word) :=
  ∀i a,w[i]?=some a → slice x (j+site i) 34=gate (allow i) a

theorem enters (w : Word) : Input (load w) w := by
  intro i a h
  have l : i<w.length := (List.getElem?_eq_some_iff.mp h).choose
  apply List.ext_getElem
  · rw [length_slice,(widths _ _).1]
  intro k u v
  have c : k<68 := by simpa using u
  have r : (site i+k).toNat/68=i := by unfold site;omega
  have s : (site i+k).toNat%68=k := by unfold site;omega
  rw [get_slice,load]
  simp only [r,s,if_pos (show 0≤site i+k ∧ i<w.length by unfold site;omega),h]
  rw [Option.getD_some,List.getElem?_eq_getElem v]; rfl

theorem Input.start (h : Input x w) : Blocks x 68 8 44 X w := by
  intro i a e
  rw [show (44:Int)+(↑(68:Nat):Int)*↑i=site i+44 by unfold site;omega]
  exact input (h i a e)

theorem Input.stage (h : Input x w) : Store (run x 17) 17 w := by
  intro i a e
  rw [Int.add_comm]
  exact write (h i a e)

variable {j : Int}

theorem Store.record (h : Store x j w) : Blocks x 68 12 (j+18) Y w := by
  intro i a e
  rw [show j+18+(↑(68:Nat):Int)*↑i=j+site i+18 by unfold site;omega]
  exact generated (h i a e)

theorem Store.next (h : Store x j w) :
    Blocks (run x 13) 136 8 (j+13) X (Track.thin w) := by
  intro i a e
  rw [Track.thin_at] at e
  have r := consume (h (2*i) a e)
  rw [show j+site (2*i)+13=j+13+136*↑i by unfold site;omega,
    show allow (2*i)=true by simp [allow],output,if_pos rfl] at r
  exact r

theorem Store.erased (h : Store x j w) (e : w[2*i+1]?=some a) :
    slice (run x 13) (j+13+site (2*i+1)) 8=blank := by
  have r := consume (h (2*i+1) a e)
  rw [show j+site (2*i+1)+13=j+13+site (2*i+1) by omega,
    show allow (2*i+1)=false by simp [allow],output,if_neg (by decide)] at r
  exact r

end Rule30.TrackKiln
