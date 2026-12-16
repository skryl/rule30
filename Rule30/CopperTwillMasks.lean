import Rule30.CopperTwillStream

/-! Each initial cell is controlled by at most one letter. The index of this letter is determined by the alphabet layout and input width. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

variable {α : Type} (p : Plan α)

def index (n j : Nat) :=
  if j<n+1 then j-1 else (j-(n+1))/(2*p.n+1)
def owner (n : Nat) (i : Int) := index p n (Weft.owner (width p n) i)

theorem lineSize (x : α) : (lines p x).length=2*p.n+1 := by
  rw [lines,List.length_cons,labelsSize]

theorem isolateLine (u v : List α) (l : u.length=v.length) (j : Nat)
    (h : u[j/(2*p.n+1)]?=v[j/(2*p.n+1)]?) : (scan p u)[j]?=(scan p v)[j]? := by
  induction u generalizing v j with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at l
    | cons y v =>
      simp only [scan,List.flatMap_cons]
      by_cases e : j<2*p.n+1
      · rw [Nat.div_eq_of_lt e,List.getElem?_cons_zero,List.getElem?_cons_zero] at h
        rw [List.getElem?_append_left (by rw [lineSize];omega),
          List.getElem?_append_left (by rw [lineSize];omega),Option.some.inj h]
      rw [List.getElem?_append_right (by rw [lineSize];omega),
        List.getElem?_append_right (by rw [lineSize];omega),lineSize,lineSize]
      rw [show j/(2*p.n+1)=(j-(2*p.n+1))/(2*p.n+1)+1 by
        rw [←Nat.add_div_right _ (by omega),Nat.sub_add_cancel (by omega)],
        List.getElem?_cons_succ,List.getElem?_cons_succ] at h
      exact ih v (by simpa using l) _ h

theorem isolate (u v : List α) (l : u.length=v.length) (j : Nat)
    (h : u[index p u.length j]?=v[index p u.length j]?) : (agenda p u)[j]?=(agenda p v)[j]? := by
  rw [agenda,agenda]
  by_cases e : j<u.length+1
  · rw [List.getElem?_append_left (by rw [size];omega),
      List.getElem?_append_left (by rw [size];omega)]
    rw [index,if_pos e] at h
    cases j
    · rfl
    simp only [leadIn,List.getElem?_cons_succ,List.getElem?_map]
    rw [Nat.add_sub_cancel] at h
    rw [h]
  rw [List.getElem?_append_right (by rw [size];omega),
    List.getElem?_append_right (by rw [size];omega),size,size,←l]
  rw [index,if_neg e] at h
  exact isolateLine p _ _ l _ h

theorem independent (u v : List α) (l : u.length=v.length) (i : Int)
    (h : u[owner p u.length i]?=v[owner p u.length i]?) : row p u i=row p v i := by
  apply Weft.isolated
  · rw [total,total,l]
  rw [total]
  exact isolate p _ _ l _ h

def encoding (input : List Bool → List α) :=
  code (fun w => padded 0 (agenda p (input w))) (fun _ => .first)

theorem periodic (input : List Bool → List α) (w : List Bool) :
    (encoding p input).row w=row p (input w) := by
  rw [encoding,encoded];rfl

end Rule30.Copper.Twill
