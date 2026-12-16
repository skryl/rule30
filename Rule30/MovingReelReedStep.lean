import Rule30.MovingReelReedRead

/-!
For an ordinary instruction we spell both possible exits. On an
already stopped label the machine stutters. Each label carries a
flag from the program table. Selection suppresses all flags except
the one carried by the actual successor label.
-/
namespace Rule30.MovingReel.Reed
open Needle (Glyph word current alphabet)
open Spool (Frames archive select)
open DoubleRelay.Bobbin.Track (Alphabet)

variable {Q α : Type} {i n : Nat}

def flag (p : Q → Two.Instr Q) : Glyph Q → Bool
  | .label q => match p q with | .halt => true | _ => false
  | _ => false

def spell (p : Q → Two.Instr Q) (q : Q) :=
  match p q with
  | .halt => Needle.slot 2 2 q q
  | op => Needle.spelling op

def route (p : Q → Two.Instr Q) (v : List (Glyph Q)) :=
  match current v with
  | some q => v.flatMap (spell p q)
  | none => []

def frames (p : Q → Two.Instr Q) (v : List (Glyph Q)) := archive v++route p v

theorem small (p : Q → Two.Instr Q) (q : Q) (g : Glyph Q) :
    (spell p q g).length≤4 := by
  unfold spell
  cases p q <;> first | exact Needle.short _ _ | cases g <;> simp [Needle.slot]

def budget (n : Nat) := 6*n+2

theorem bound (p : Q → Two.Instr Q) (v : List (Glyph Q)) :
    (frames p v).length≤budget v.length := by
  rw [frames,List.length_append,Spool.arity,budget,route]
  cases current v with
  | none => simp;omega
  | some q =>
    have h := Spool.sum _ (small p q) v
    dsimp only;omega

theorem next (p : Q → Two.Instr Q) (s : Two.Config Q) :
    select false (frames p (word s))=word (Two.step p s) := by
  rw [frames,Spool.archived]
  by_cases h : Two.stopped p s
  · unfold Two.stopped at h
    simp only [route,Needle.pointer,spell,h,Two.step]
    rw [Needle.blocks,Needle.even,Needle.even,Needle.jump]
    simp [word]
  rw [←Needle.live p s h,route,Needle.route,Needle.pointer]
  unfold Two.stopped at h
  dsimp only [spell]
  cases e : p s.pc <;> first | rfl | contradiction

theorem flagged (p : Q → Two.Instr Q) (s : Two.Config Q) :
    (∃g∈word s,flag p g=true) ↔ Two.stopped p s := by
  unfold Two.stopped
  constructor
  · rintro ⟨g,h,d⟩
    simp [word] at h
    rcases h with (⟨_,rfl⟩|⟨_,rfl⟩|rfl)
    · contradiction
    · contradiction
    unfold flag at d
    cases e : p s.pc <;> simp [e] at d ⊢
  intro h
  exact ⟨.label s.pc,by simp [word],by simp [flag,h]⟩

def collect (pin : Nat → Option α) : Nat → Nat → List α
  | _,0 => []
  | i,n+1 => (pin i).toList++collect pin (i+1) n

theorem gathered (pin : Nat → Option α) {w : Frames α}
    (e : ∀j,pin (i+j)=w[j]?.join) (l : w.length≤n) :
    collect pin i n=w.filterMap id := by
  induction n generalizing w i with
  | zero =>
    rw [show w=[] from List.eq_nil_of_length_eq_zero (by omega)];rfl
  | succ n ih =>
    cases w with
    | nil =>
      have h : pin i=none := e 0
      have g : ∀j,pin (i+1+j)=([] : Frames α)[j]?.join := by
        intro j;rw [show i+1+j=i+(j+1) by omega,e];rfl
      rw [collect,h,ih g (by simp)];rfl
    | cons x w =>
      have h : pin i=x := e 0
      have g : ∀j,pin (i+1+j)=w[j]?.join := by
        intro j;rw [show i+1+j=i+(j+1) by omega,e,List.getElem?_cons_succ]
      rw [collect,h,ih g (by simp at l;exact l),List.filterMap_cons]
      cases x <;> rfl

def letters (a : Alphabet α) (z : Row) (n : Nat) := collect (read a (receiver z)) 0 n

theorem received (a : Alphabet α) (f : α → Bool) (w : Frames α) (l : w.length≤n) :
    letters a (row a f w) n=select false w := by
  rw [letters,←clean]
  exact gathered _ (fun j=>by rw [Nat.zero_add,output]) (by rw [unchanged];exact l)

end Rule30.MovingReel.Reed
