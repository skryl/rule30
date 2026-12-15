import Rule30.HiddenTileRestartCode

/-!
A signed carry-save front end. Three signs become one sign in the
same column and one in the next column. The installer uses XOR and
majority gates. It leaves residual columns as pairs or quartets
for the physical detector to compare.
-/
namespace Rule30.HiddenTile.Carry
open Restart (Bits Job two four)

def sign (a : Bool) : Int := if a then 1 else -1
def value (xs : Bits) : Int := (xs.count true:Int)-xs.count false
def sumBit (a b c : Bool) := (a ^^ b ^^ c)
def carryBit (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem three (a b c : Bool) :
    sign a+sign b+sign c=sign (sumBit a b c)+2*sign (carryBit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem cons (a : Bool) (w : Bits) : value (a::w)=sign a+value w := by
  unfold value sign
  cases a <;> simp [List.count_cons] <;> omega

theorem append (u v : Bits) : value (u++v)=value u+value v := by
  unfold value
  simp only [List.count_append]
  omega

theorem parity (w : Bits) : value w%2=↑(w.length%2) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [cons,List.length_cons]
    unfold sign
    cases b <;> simp <;> omega

/-- Compress the leading triple until a single sign remains. -/
def bundle (a : Bool) : Bits → Bool × Bits
  | b::c::xs =>
    let q := bundle (sumBit a b c) xs
    (q.1,carryBit a b c::q.2)
  | _ => (a,[])

theorem packed (a : Bool) (xs : Bits) (e : xs.length%2=0) :
    2*(bundle a xs).2.length=xs.length ∧
    value (a::xs)=sign (bundle a xs).1+2*value (bundle a xs).2 := by
  match xs with
  | [] =>
    rw [show bundle a []=(a,[]) by rfl,cons]
    simp [show value []=0 by rfl]
  | [_] => simp at e
  | b::c::xs =>
    simp only [List.length_cons] at e
    have z := packed (sumBit a b c) xs (by omega)
    rw [cons] at z
    rw [bundle]
    simp only [List.length_cons,cons]
    have := three a b c
    exact ⟨by omega,by omega⟩

def pad (xs : Bits) := if xs.length%4=0 then xs else false::true::xs

theorem padding (xs : Bits) (e : xs.length%2=0) :
    (pad xs).length%4=0 ∧ (pad xs).length≤xs.length+2 ∧ value (pad xs)=value xs := by
  unfold pad
  split
  · exact ⟨by omega,by omega,rfl⟩
  simp only [List.length_cons,cons,show sign false= -1 by rfl,show sign true=1 by rfl]
  exact ⟨by omega,by omega,by omega⟩

structure Column where
  job : Job
  high : Bits

def cut (a b : Bool) (xs : Bits) : Column :=
  match xs with
  | [c,d] => ⟨four a b c d 2,[]⟩
  | _ =>
    let q := bundle b (pad xs)
    ⟨two a q.1 1,q.2⟩

theorem small (a b : Bool) : (two a b 1).mismatch ↔ sign a+sign b≠0 := by
  change [false,a,b].count true≠1 ↔ _
  cases a <;> cases b <;> decide

theorem last (a b c d : Bool) : (four a b c d 2).mismatch ↔ value [a,b,c,d]≠0 := by
  change [false,a,b,c,d].count true≠2 ↔ _
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The contribution of a residual pair is at most two in absolute
value. The remaining columns have weight divisible by four. -/
theorem splitPair (a b : Bool) (xs : Bits) (e : xs.length%2=0) :
    (two a b 1).mismatch ∨ value xs≠0 ↔ sign a+sign b+2*value xs≠0 := by
  have := parity xs
  rw [small]
  unfold sign
  cases a <;> cases b <;> simp <;> omega

def Fits (j : Job) := j.size≤6053 ∧ Difference.stop j.threshold j.word.length≤39610

theorem column (a b : Bool) (xs : Bits) (e : xs.length%2=0) :
    let q := cut a b xs
    q.high.length%2=0 ∧ 2*q.high.length≤xs.length+2 ∧ Fits q.job ∧
    (q.job.mismatch ∨ value q.high≠0 ↔ value (a::b::xs)≠0) := by
  unfold cut
  split
  · rename_i c d
    exact ⟨rfl,by simp,by exact ⟨Nat.le_refl _, by change Difference.stop 2 5≤39610;decide⟩,
      by simp only [last,show value []=0 by rfl,ne_eq,not_true_eq_false,or_false]⟩
  have p := padding xs e
  have z := packed b (pad xs) (by omega)
  dsimp only
  have h : (bundle b (pad xs)).2.length%2=0 := by omega
  refine ⟨h,by omega,⟨by change 3771≤6053;decide,by change Difference.stop 1 3≤39610;decide⟩,?_⟩
  rw [splitPair _ _ _ h,cons,cons]
  rw [cons] at z
  omega

end Rule30.HiddenTile.Carry
