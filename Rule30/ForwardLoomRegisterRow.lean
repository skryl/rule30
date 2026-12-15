import Rule30.ForwardLoomRegisterValve

/-! A finite patch on the same exteriors for every finite register
input. Its western part depends only on the contact and deadline. -/
namespace Rule30.ForwardLoom.Register
open Rotor.Front.Pair.Compass.Queue.Flare
open Valve (aligned join west ray)

def pad (n d : Nat) := 143*(n+d+1)

def origin (n d : Nat) : Int := site (n+1)-↑(pad n d)

def row (n d y : Nat) := join (Rounds.install (n+1) y) d

def code (n d k : Nat) (f : List Bool → Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := origin n d
  data w := List.ofFn fun i : Fin (pad n d+k) => row n d (f w) (origin n d+↑i.val)

theorem layout (n d k : Nat) (f : List Bool → Nat) (w : List Bool) :
    (code n d k f).start w=origin n d ∧ ((code n d k f).data w).length=pad n d+k := by
  simp [code]

theorem encode {n d k : Nat} {f : List Bool → Nat} {w : List Bool}
    (h : aligned (n+1) d) (u : f w<2^k) :
    (code n d k f).row w=row n d (f w) := by
  funext i
  rw [Encoding.row,row,join]
  simp only [code,List.get_eq_getElem,List.length_ofFn]
  by_cases a : i<origin n d
  · have e : i<11-32*↑d := by dsimp [origin,pad,site] at a;omega
    rw [if_pos a,if_pos (by dsimp [ray];omega),Valve.below _ _ e,Valve.plain]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.length_ofFn,
      List.getElem_ofFn]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    dsimp [origin,site,pad,aligned] at *
    omega
  rw [if_neg a]
  split
  · rw [List.getElem_ofFn,show origin n d+↑(i-origin n d).toNat=i by omega]
    rfl
  rename_i z
  have b : site (n+1)+↑k≤i := by unfold origin at *;omega
  rw [if_neg (by dsimp [ray,site] at *;omega),Rounds.install,if_neg (by omega),
     Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u
       (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [Watched.code,Period.read]

theorem initial {n d y : Nat} (a : aligned (n+1) d) (v : y%2048=632) :
    Merged (row n d y) n d :=
  ⟨_,⟨Rounds.base _ _,(Rounds.packed (Rounds.initial _ _) 11).trans v⟩,a,rfl⟩

end Rule30.ForwardLoom.Register
