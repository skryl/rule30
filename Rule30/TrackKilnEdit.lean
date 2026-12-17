import Rule30.TrackKilnSource

/-!
The intermediate twelve-cell records are genuine inputs. At tick 17
change their two data cells, independently in every block if desired.
The complete subsequent eight-cell outputs obey the same local rule.
No other site, including either guard, changes in the comparison.
-/
namespace Rule30.TrackKiln
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false
set_option maxHeartbeats 2000000

def arm (q u v : Bool) := lead q ++ [false,false,u,v] ++ List.replicate 12 false

def response (q u v : Bool) : Word :=
  if q then [u,!u,false,false,false,false,false,!u && !v] else blank

theorem legal (q a : Bool) :
    gate q a=arm q (!a) a ∧ output q a=response q (!a) a := by
  decide +revert +kernel

theorem lookup (q u v : Bool) :
    (arm q u v).length=34 ∧ Wire.evolve (arm q u v) 13=response q u v := by
  decide +revert +kernel

/-- Inserting the all-low pair in a retained record flips its last bit.
A deleted high in either valid record thus has a one-site witness. -/
theorem delete (a : Bool) :
    (response true (!a) a)[7]?=some false ∧ (response true false false)[7]?=some true := by
  cases a <;> decide

def inject (x : Row) (n : Nat) (u v : Nat → Bool) (j : Int) : Bool :=
  let i := j.toNat/68
  if 0≤j ∧ i<n then
    if j.toNat%68=37 then u i else if j.toNat%68=38 then v i else x j
  else x j

variable {x : Row} {w : Word} {i : Nat} {a : Bool}

theorem untouched (x : Row) (n : Nat) (u v : Nat → Bool) (j : Int)
    (h : ∀i,i<n → j≠site i+37 ∧ j≠site i+38) :
    inject x n u v j=x j := by
  simp only [inject]
  split
  · rename_i l
    obtain ⟨g,r⟩ := h _ l.2
    unfold site at g r
    rw [if_neg (by omega),if_neg (by omega)]
  rfl

private theorem place (q a u v : Bool) (k : Nat) (l : k<34) :
    (arm q u v)[k]?=
      if k=20 then some u else if k=21 then some v else (gate q a)[k]? := by
  have e : ∀q a u v : Bool,∀k : Fin 34,
      (arm q u v)[k.val]?=if k.val=20 then some u else if k.val=21 then some v
        else (gate q a)[k.val]? := by decide +kernel
  exact e q a u v ⟨k,l⟩

theorem Store.changed (h : Store x 17 w) (e : w[i]?=some a) (u v : Nat → Bool) :
    slice (inject x w.length u v) (17+site i) 34=arm (allow i) (u i) (v i) := by
  have b : i<w.length := (List.getElem?_eq_some_iff.mp e).choose
  have s := h i a e
  apply List.ext_getElem
  · rw [length_slice,(lookup _ _ _).1]
  intro k l r
  have c : k<34 := by simpa using l
  have d := place (allow i) a (u i) (v i) k c
  rw [List.getElem?_eq_getElem r,←s,List.getElem?_eq_getElem
    (by simpa using c : k<(slice x (17+site i) 34).length),get_slice] at d
  have g : (17+site i+k).toNat/68=i := by unfold site;omega
  have m : (17+site i+k).toNat%68=17+k := by unfold site;omega
  rw [get_slice,inject]
  simp only [g,m,if_pos (show 0≤17+site i+k ∧ i<w.length by unfold site;omega)]
  by_cases f : k=20
  · subst k;simpa using (Option.some.inj (by simpa using d : some _=some (u i))).symm
  by_cases z : k=21
  · subst k;simpa using (Option.some.inj (by simpa using d : some _=some (v i))).symm
  rw [if_neg (by omega),if_neg (by omega)]
  simp [f,z] at d
  exact d.symm

theorem Store.answer (h : Store x 17 w) (e : w[i]?=some a) (u v : Nat → Bool) :
    slice (run (inject x w.length u v) 13) (30+site i) 8=response (allow i) (u i) (v i) := by
  have l := (lookup (allow i) (u i) (v i)).2
  rw [←h.changed e u v,show 34=8+2*13 by rfl,Wire.evolve_slice,
    show 17+site i+↑(13:Nat)=30+site i by omega] at l
  exact l

def value (w : Word) (i : Nat) := w[i]?.getD false
def put (x : Row) (w : Word) := inject x w.length (fun i => !value w i) (value w)

theorem Store.put (h : Store x 17 w) (v : Word) (l : v.length=w.length) :
    Store (TrackKiln.put x v) 17 v := by
  intro i b e
  obtain ⟨bnd,_⟩ := List.getElem?_eq_some_iff.mp e
  have r : i<w.length := by omega
  have d := h.changed (List.getElem?_eq_getElem r) (fun i => !value v i) (value v)
  rw [TrackKiln.put,l,d,(legal _ _).1,value,e]
  rfl

end Rule30.TrackKiln
