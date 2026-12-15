import Rule30.HiddenTileDifferencePacket

/-!
Changing a contiguous range of inputs can only affect the matching
range of physical packets. Cut between two fields. The western
portion is a function of the second field and both lengths. The
eastern portion depends only on the first field and both lengths.
-/
namespace Rule30.HiddenTile.Difference

open Balance (position launch)
abbrev Tape := List Bool

theorem outside (k : Nat) (a u v b : Tape) (len : u.length=v.length) (i : Int)
    (h : i<position k (a.length+u.length+b.length) (a.length+u.length) ∨
      position k (a.length+u.length+b.length) a.length≤i) :
    (code k).row (a++u++b) i=(code k).row (a++v++b) i := by
  induction u generalizing a v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at len
      have f := replace k a (u++b) x i
      have g := replace k a (u++b) y i
      dsimp only at f g
      have e := ih (a++[y]) v len (by
        unfold position launch Balance.port Balance.time at *
        simp only [List.length_append,List.length_cons,List.length_nil] at *
        omega)
      have z (l : Bool) : ¬ (position k (a++l::(u++b)).length (a.length+1)≤i ∧
          i<position k (a++l::(u++b)).length (a.length+1)+8280) := by
        unfold position launch Balance.port Balance.time at *
        simp only [List.length_append,List.length_cons] at *
        omega
      rw [if_neg (z _)] at f g
      simp only [List.append_assoc,List.cons_append,List.nil_append] at e ⊢
      exact f.trans (g.symm.trans e)

def boundaryIndex (k m n : Nat) := (position k (m+n) m-base k (m+n)).toNat
def westHalf (k m : Nat) (y : Tape) :=
  (patch k (List.replicate m false++y)).take (boundaryIndex k m y.length)
def eastHalf (k n : Nat) (x : Tape) :=
  (patch k (x++List.replicate n false)).drop (boundaryIndex k x.length n)

theorem location (k m n : Nat) :
    base k (m+n)+↑(boundaryIndex k m n)=position k (m+n) m := by
  unfold boundaryIndex position launch Balance.port Balance.time base stop
  omega

theorem westCut (k : Nat) (x y : Tape) :
    (patch k (x++y)).take (boundaryIndex k x.length y.length)=westHalf k x.length y := by
  have a (i : Int) (l : i<position k (x.length+y.length) x.length) :
      board k (x++y) i=board k (List.replicate x.length false++y) i := by
    have e := outside k [] x (List.replicate x.length false) y (by simp) i
      (.inl (by simpa using l))
    simpa only [List.nil_append,encoded] using e
  apply List.ext_getElem
  · simp [westHalf,patch]
  intro i h g
  have t : i<boundaryIndex k x.length y.length := by
    rw [List.length_take] at h;omega
  simp only [westHalf,List.getElem_take]
  simp only [patch,List.getElem_ofFn,List.length_append,List.length_replicate]
  apply a
  have := location k x.length y.length
  omega

theorem eastCut (k : Nat) (x y : Tape) :
    (patch k (x++y)).drop (boundaryIndex k x.length y.length)=eastHalf k y.length x := by
  have a (i : Int) (l : position k (x.length+y.length) x.length≤i) :
      board k (x++y) i=board k (x++List.replicate y.length false) i := by
    have e := outside k x y (List.replicate y.length false) [] (by simp) i
      (.inr (by simpa using l))
    simpa only [List.append_nil,encoded] using e
  apply List.ext_getElem
  · simp [eastHalf,patch]
  intro i h g
  simp only [eastHalf,List.getElem_drop]
  simp only [patch,List.getElem_ofFn,List.length_append,List.length_replicate]
  apply a
  have := location k x.length y.length
  omega

theorem partition (k : Nat) (x y : Tape) :
    patch k (x++y)=westHalf k x.length y++eastHalf k y.length x := by
  rw [←westCut,←eastCut,List.take_append_drop]

end Rule30.HiddenTile.Difference
