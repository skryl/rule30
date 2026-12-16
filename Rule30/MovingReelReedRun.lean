import Rule30.MovingReelReedStep

/-!
One instruction from a finite seed. Both exits of a test are laid
out in their fixed order. The program index used to expand the
input is supplied at installation. There is no claim of reloading
that index on the same trajectory.
-/
namespace Rule30.MovingReel.Reed
open Needle (Glyph word alphabet)
open Spool (archive)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)

theorem localAlarm {x y : Row} (e : ∀j,(-75:Int)≤j → j≤72 → x j=y j) :
    alarm x ↔ alarm y := by
  have h : ∀j,(-9:Int)≤j → j≤6 → run x 66 j=run y 66 j :=
    fun _ _ _=>light_cone (fun i _ _=>e i (by omega) (by omega))
  rw [alarm,alarm,hit,hit,hit,hit,mark,mark,mark,mark,
    Center.words_equal (x:=x) (y:=y) (b:= -9) (fun i _=>e _ (by omega) (by omega)),
    Center.words_equal (x:=run x 66) (y:=run y 66) (b:= -9)
      (fun i _=>h _ (by omega) (by omega)),e 6 (by decide) (by decide),h 6 (by decide) (by decide)]

variable {m n i : Nat} (p : Fin m → Two.Instr (Fin m))
variable {u v : List (Glyph (Fin m))}

def seed (v : List (Glyph (Fin m))) := row (alphabet m) (flag p) (frames p v)

theorem exterior (v : List (Glyph (Fin m))) (j : Int)
    (l : j<edge (stride (alphabet m)*budget v.length) ∨ 16<j) :
    seed p v j=Rotor.Front.Pair.Compass.Queue.Flare.bit (246+j) := by
  apply finite
  rw [count]
  have g := Nat.mul_le_mul_left (stride (alphabet m)) (bound p v)
  unfold edge at *
  omega

theorem archivePin (v : List (Glyph (Fin m))) (l : i≤v.length) :
    read (alphabet m) (sender (seed p v)) (2*i+1)=v[i]? := by
  rw [seed,input _ _ _ (by rw [frames,List.length_append,Spool.arity];omega),frames,
    Spool.original _ _ l]

theorem injective (e : seed p u=seed p v) : u=v := by
  have h (i : Nat) (l : i≤u.length) (r : i≤v.length) : u[i]?=v[i]? := by
    rw [←archivePin p u l,←archivePin p v r,e]
  have d : u.length=v.length := by
    by_cases a : u.length<v.length
    · have g := h _ (Nat.le_refl _) (Nat.le_of_lt a)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem a] at g
      contradiction
    by_cases b : v.length<u.length
    · have g := h _ (Nat.le_of_lt b) (Nat.le_refl _)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem b] at g
      contradiction
    omega
  apply List.ext_getElem?
  intro i
  by_cases l : i≤u.length
  · exact h i l (by omega)
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem source {s t : Two.Config (Fin m)} (e : seed p (word s)=seed p (word t)) : s=t :=
  Option.some.inj ((Needle.decode s).symm.trans
    ((congrArg Needle.read (injective p e)).trans (Needle.decode t)))

variable (s : Two.Config (Fin m))

theorem successor (l : budget (word s).length≤n) :
    letters (alphabet m) (seed p (word s)) n=word (Two.step p s) := by
  rw [seed,received _ _ _ (Nat.le_trans (bound p _) l),next]

theorem halt :
    (∃t,alarm (run (seed p (word s)) t)) ↔ Two.stopped p (Two.step p s) := by
  rw [seed,occurs,next,flagged]

theorem agreement (l : budget (word s).length≤n) :
    Needle.read (letters (alphabet m) (seed p (word s)) n)=some (Two.step p s) ∧
    ((∃t,alarm (run (seed p (word s)) t)) ↔ Two.stopped p (Two.step p s)) :=
  ⟨by rw [successor _ _ l,Needle.decode],halt _ _⟩

end Rule30.MovingReel.Reed
