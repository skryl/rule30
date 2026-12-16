import Rule30.PentaSlantBand

/-! Arbitrary independent fields, including blanks in any positions.
Each active left frame first appends 100 and each active right frame
first appends 010. The order of those high phases matters on later
sweeps. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def frame (x b : Bool) : Word := [b && (!x),b,b && x,false]
def field (x : Bool) (u : Word) := u.flatMap (frame x)
def input (u v : Word) := field false u++field true v

theorem width (x : Bool) (u : Word) : (field x u).length=4*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [show field x (b::u)=frame x b++field x u by rfl,List.length_append,
      show (frame x b).length=4 by rfl,ih,List.length_cons]
    omega

theorem size (u v : Word) : (input u v).length=4*(u.length+v.length) := by
  rw [input,List.length_append,width,width];omega

theorem highFrame (x b : Bool) (k : Nat) (l : k%2=0) :
    highs k (frame x b)=if b then [x,!x] else [] := by
  have z : phase k=false := decide_eq_false (by omega)
  cases x <;> cases b <;> simp [highs,frame,later,z]

theorem start (x : Bool) (u : Word) (k : Nat) (l : k%2=0) :
    highs k (field x u)=alt x (2*u.count true) := by
  induction u generalizing k with
  | nil => rfl
  | cons b u ih =>
    rw [show field x (b::u)=frame x b++field x u by rfl,concat,highFrame x b k l,
      show (frame x b).length=4 by rfl,ih _ (by omega)]
    cases b
    · simp
    rw [List.count_cons_self,show 2*(u.count true+1)=2*u.count true+1+1 by omega]
    simp [alt]

theorem initial (u v : Word) :
    Present (input u v) 0 (phase (2*u.count true+2*v.count true))
      (runs false (2*u.count true) (2*v.count true)) := by
  change phase (0+(input u v).length)=_ ∧ highs 0 (input u v)=_
  rw [size,input,concat,width,start _ _ _ rfl,start _ _ _ (by omega)]
  simp [runs,opposite,phase];omega

theorem compare (u v : Word) :
    drains (input u v) ↔ u.count true<v.count true ∨ 2*v.count true≤u.count true := by
  rw [criterion (show Seen (input u v) false (2*u.count true) (2*v.count true)
    from ⟨0,initial u v⟩)]
  simp [band];omega

theorem survives (u v : Word) :
    Returns (input u v) ↔ v.count true≤u.count true ∧ u.count true<2*v.count true := by
  constructor
  · intro h
    have g := mt (compare u v).mpr (forever h)
    omega
  intro h
  have e := solve (input u v) false _ _ ⟨0,initial u v⟩
  apply e.1
  simp [band];omega

def words (x : Bool) (u : Word) := produced (alt x (2*u.count true))

theorem one (x : Bool) (b : Bool) (u : Word) :
    words x (b::u)=
      (if b then (if x then [false,true,false] else [true,false,false]) else [])++words x u := by
  cases b
  · simp [words]
  rw [words,List.count_cons_self,show 2*(u.count true+1)=2*u.count true+1+1 by omega]
  cases x <;> rfl

theorem amount (x : Bool) (u : Word) :
    (words x u).length=3*u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [one,List.length_append,ih]
    cases b <;> cases x <;> simp <;> omega

theorem both (u v : Word) :
    produced (highs 0 (input u v))=words false u++words true v := by
  rw [input,concat,width,start _ _ _ rfl,start _ _ _ (by omega)]
  exact List.flatMap_append

theorem dataPrefix (u v rest : Word) :
    tape (input u v++rest) (4*(u.length+v.length))=
      rest++(words false u++words true v) := by
  have h := block (input u v++rest) 0 (input u v) rest rfl
  rwa [Nat.zero_add,size,both] at h

theorem generated (u v : Word) :
    tape (input u v) (input u v).length=words false u++words true v := by
  simpa [←size u v] using dataPrefix u v []

end Rule30.Penta.Slant
