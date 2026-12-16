import Rule30.MovingReelReflexFork

/-!
The input is archived in erased frames. The first physical output
is the complete expansion of the actual successor instruction. The
second output is the new counter word, and its marked flag exactly
detects the final halt label.
-/
namespace Rule30.MovingReel.Reflex
open Needle (Glyph word alphabet)
open Reed (stride flag)
open Spool (Frames select)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)

variable {α Q : Type} {m i k : Nat}

def archive : List α → Frames α
  | [] => [none,none,none,none]
  | g::w => none::some g::none::none::archive w

def frames (p : Q → Two.Instr Q) (v : List (Glyph Q)) :=
  archive v++v.flatMap (expand p)

theorem arity (v : List α) : (archive v).length=4*v.length+4 := by
  induction v with
  | nil => rfl
  | cons g v ih => simp [archive,ih,Nat.mul_succ]

theorem oldSlot (v : List α) (w : Frames α) (l : i≤v.length) :
    (archive v++w)[4*i+1]?.join=v[i]? := by
  induction v generalizing i with
  | nil => rw [show i=0 by simp at l;exact l];rfl
  | cons g v ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 4*(i+1)+1=4*i+1+1+1+1+1 by omega]
      exact ih (by simp at l;exact l)

theorem before (v : List α) (w : Frames α) :
    (thin false (archive v++w)).filterMap id=(thin false w).filterMap id := by
  induction v with
  | nil => rfl
  | cons g v ih => exact ih

theorem after (v : List α) (w : Frames α) :
    select false (thin false (archive v++w))=select false (thin false w) := by
  induction v with
  | nil => rfl
  | cons g v ih => exact ih

def budget (n : Nat) := 8*n+4

theorem bound (p : Q → Two.Instr Q) (v : List (Glyph Q)) :
    (frames p v).length≤budget v.length := by
  have g : ∀r,(expand p r).length≤4 := by intro r;cases r <;> simp [expand]
  rw [frames,List.length_append,arity,budget]
  have := Spool.sum _ g v
  omega

variable {p : Fin m → Two.Instr (Fin m)} {v w : List (Glyph (Fin m))}

def seed (p : Fin m → Two.Instr (Fin m)) (v : List (Glyph (Fin m))) :=
  row (alphabet m) (flag p) (frames p v)

theorem exterior (j : Int)
    (l : j<edge (stride (alphabet m)*budget v.length) ∨ 16<j) :
    seed p v j=bit (246+j) := by
  apply finite
  rw [series,count]
  have g := Nat.mul_le_mul_left (stride (alphabet m)) (bound p v)
  unfold edge at *
  omega

theorem archivePin (l : i≤v.length) :
    Reed.read (alphabet m) (pin 32 5 (seed p v)) (4*i+1)=v[i]? := by
  rw [seed,old,frames,oldSlot _ _ l]

theorem injective (e : seed p v=seed p w) : v=w := by
  have h (i : Nat) (l : i≤v.length) (r : i≤w.length) : v[i]?=w[i]? := by
    rw [←archivePin (p:=p) l,←archivePin (p:=p) r,e]
  have d : v.length=w.length := by
    by_cases a : v.length<w.length
    · have g := h _ (Nat.le_refl _) (Nat.le_of_lt a)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem a] at g
      contradiction
    by_cases b : w.length<v.length
    · have g := h _ (Nat.le_of_lt b) (Nat.le_refl _)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem b] at g
      contradiction
    omega
  apply List.ext_getElem?
  intro i
  by_cases l : i≤v.length
  · exact h i l (by omega)
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem source {s t : Two.Config (Fin m)} (e : seed p (word s)=seed p (word t)) : s=t :=
  Option.some.inj ((Needle.decode s).symm.trans
    ((congrArg Needle.read (injective e)).trans (Needle.decode t)))

theorem uses (l : i<stride (alphabet m)*(frames p v).length) :
    let z := seed p v
    run z (77*i+44) 6=(run z (77*i+41) 6 && !run z (77*i+42) 5) := by
  let w := series (alphabet m) (flag p) (frames p v)
  have h : i<w.length := by unfold w series;rw [count];exact l
  exact (visit (ready w) (List.getElem?_eq_getElem h)).2.2.2.2

variable {n z a b c d : Fin m} (s : Two.Config (Fin m)) (e : Fork p s.pc n z a b c d)

include e

theorem intermediate (l : budget (word s).length≤k) :
    packet (alphabet m) 41 (seed p (word s)) k=
      (Needle.route p (word (Two.step p s))).filterMap id := by
  rw [seed,stored _ _ (Nat.le_trans (bound _ _) l),frames,before,handoff s e]

theorem successor (l : budget (word s).length≤k) :
    packet (alphabet m) 44 (seed p (word s)) k=word (Two.step p (Two.step p s)) := by
  rw [seed,final _ _ (Nat.le_trans (bound _ _) l),frames,after,result s e]

theorem halt :
    (∃t,alarm (run (seed p (word s)) t)) ↔ Two.stopped p (Two.step p (Two.step p s)) := by
  rw [seed,occurs,frames,after,result s e,Reed.flagged]

end Rule30.MovingReel.Reflex
