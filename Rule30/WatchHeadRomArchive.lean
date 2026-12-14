import Rule30.WatchHeadRomMemory

/-!
An extra copy of the input lives in independent tiles after the
program. At each reset the two raw archive cells say whether the
entry is present and, if present, its bit. At one-head launches
the same tile gates also emit presence on phase zero and the
saved bit on the other three phases.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)

def entry (r : Source) (i : Nat) := lane (boundary r+i)+150
def pair (x : Row) (j : Int) := (x j,x (j+1))
def tag (h : Option Bool) := (h.isSome,h.getD false)

theorem tagUnique {x y : Option Bool} (h : tag x=tag y) : x=y := by
  cases x with
  | none => cases y <;> simp_all [tag]
  | some a => cases y <;> simp_all [tag]

theorem archiveIndex (r : Source) (m i : Nat) :
    (program r m).get (boundary r+i)=archive r.input[i]? := by
  simp [program,show ¬boundary r+i<boundary r by omega,show boundary r+i-boundary r=i by omega]

theorem archiveSize (r : Source) (m i : Nat) (h : i≤r.input.length) :
    boundary r+i<(program r m).length := by
  change boundary r+i<boundary r+r.input.length+1
  omega

theorem stored (r : Source) (m i : Nat) (h : i≤r.input.length) :
    pair (seed (program r m)) (entry r i)=tag r.input[i]? := by
  have e := card _ _ (archiveSize r m i h)
  rw [pair,entry,show lane (boundary r+i)+150+1=lane (boundary r+i)+↑(151:Nat) by omega,
      show lane (boundary r+i)+150=lane (boundary r+i)+↑(150:Nat) by omega,
      ←e 150 (by decide),←e 151 (by decide),tile,archiveIndex]
  cases r.input[i]? with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem echo (r : Source) (m i j : Nat) (w : Word) (h : i≤r.input.length) :
    read (state r m j (true::w)) (boundary r+i)=
      (if j%4=0 then r.input[i]?.isSome else r.input[i]?.getD false) := by
  rw [state,parallel _ _ _ _ (archiveSize _ _ _ h),answer,archiveIndex,List.head?_cons,if_pos rfl]
  have v : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  cases r.input[i]? with
  | none => rcases v with e|e|e|e <;> rw [e] <;> decide
  | some b => rcases v with e|e|e|e <;> rw [e] <;> cases b <;> decide

theorem recover (p : Nat → Word) (m : Nat) {u v : Word}
    (h : ∀ j≥0,seed (program ⟨p,u⟩ m) j=seed (program ⟨p,v⟩ m) j) : u=v := by
  have both (i : Nat) (a : i≤u.length) (b : i≤v.length) : u[i]?=v[i]? := by
    apply tagUnique
    have x := stored ⟨p,u⟩ m i a
    have y := stored ⟨p,v⟩ m i b
    have z : entry ⟨p,u⟩ i=entry ⟨p,v⟩ i := rfl
    rw [pair,z,h _ (by unfold entry lane;omega),h _ (by unfold entry lane;omega)] at x
    exact x.symm.trans y
  have l : u.length=v.length := by
    by_cases e : u.length<v.length
    · have z := both u.length (Nat.le_refl _) (by omega)
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_getElem e] at z
      contradiction
    by_cases f : v.length<u.length
    · have z := both v.length (by omega) (Nat.le_refl _)
      rw [List.getElem?_eq_getElem f,List.getElem?_eq_none (by omega)] at z
      contradiction
    omega
  apply List.ext_getElem?
  intro i
  by_cases z : i≤u.length
  · exact both i z (by omega)
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Rule30.HeadRom
