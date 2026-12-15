import Rule30.CompassBellCrestTrainBudget

/-!
Add a prefix of 2^h copies of P. It doubles under ordinary tag
commands on every pass, including all negative continuations.
The operand projections and the table are unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open Pulse (Word)

def front (h i : Nat) := expand i (List.replicate (2^h) true)
def paper (a : Input) (i : Nat) := body (front a.h i)++page a i
def seed (a : Input) := paper a 0
def atStep (a : Input) := state (seed a)
def Ready (a : Input) := Before (seed a)
def begin (h i : Nat) := 18*total h i
def visit (a : Input) (i : Nat) := begin a.h i+(36*count a.h i+offset a i)
def checkAt (h : Nat) := begin h h+(36*count h h+15)

variable {a : Input} {h i j : Nat}

theorem units (h i : Nat) : (front h i).length=count h i := by
  rw [front,expanded,List.length_replicate];rfl

theorem prefixSize (h i : Nat) : (body (front h i)).length=36*count h i :=
  by rw [bodySize,units]

theorem raw (a : Input) :
    seed a=body (List.replicate (2^a.h) true)++a.seed := rfl

theorem parse (a : Input) :
    height (seed a)=a.h ∧ leftCount (seed a)=a.m ∧ rightCount (seed a)=a.n := by
  have p (k : Nat) :
      groups (body (List.replicate k true)++a.seed)=groups a.seed := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ];exact ih
  rw [raw,height,leftCount,rightCount,p]
  exact ⟨heightCorrect a,Grid.leftCorrect a,Grid.rightCorrect a⟩

theorem tapeSize (a : Input) (i : Nat) :
    (paper a i).length=18*span a.h i := by
  rw [paper,List.length_append,prefixSize,page,tapeLength,sameSize,expanded,
    show [true].length=1 from rfl,Nat.mul_one,span,Borrow.span]
  omega

theorem generation (l : i≤a.h) : Trip (seed a) (begin a.h i) (paper a i) := by
  induction i with
  | zero => exact ⟨rfl,fun _ g => by change _<0 at g;omega⟩
  | succ i ih =>
    have p := ih (by omega)
    have g : Block start start (page a i) (page a (i+1)) := by
      rw [page,page,Borrow.advance,expandStep,show a.h-i=a.h-(i+1)+1 by omega]
      exact moves ..
    have f : Block start start (body (front a.h i)) (body (front a.h (i+1))) := by
      rw [front,front,expandStep];exact Grid.growing _
    have z := p.join (trip (show Block start start (paper a i) (paper a (i+1)) from f.append g))
    rw [tapeSize] at z
    rw [begin,total,Nat.mul_add];exact z

theorem reads (l : i≤a.h) :
    (atStep a (visit a i)).tape.head?=some (carry a i) := by
  rw [atStep,visit,(generation l).later]
  apply consumed
  change (paper a i)[_]?=_
  rw [paper,List.getElem?_append_right (by rw [prefixSize];omega),prefixSize,
    Nat.add_sub_cancel_left]
  exact token a i _

theorem reached (a : Input) :
    Trip (seed a) (begin a.h a.h) (body (front a.h a.h)++Series.tile a 0 a.h) := by
  have p := generation (a:=a) (Nat.le_refl a.h)
  rw [paper,page,Nat.sub_self] at p
  exact p

theorem first (p : a.hit) : First (seed a) (checkAt a.h) := by
  have q := (Series.hot p).prepend (Grid.growing (front a.h a.h))
  rw [prefixSize] at q
  exact (reached a).arrive q.first

theorem negative (p : ¬a.hit) :
    ∃ v,Trip (seed a) (begin a.h a.h+(paper a a.h).length) (body v) ∧ 0<v.length := by
  have z := (Grid.growing (front a.h a.h)).append (Series.cold p)
  have q := (reached a).join (trip z)
  rw [←show body (grow (front a.h a.h)++Series.out a.h)=
      body (grow (front a.h a.h))++body (Series.out a.h) by rw [body,List.flatMap_append];rfl] at q
  rw [paper,page,Nat.sub_self]
  refine ⟨_,q,?_⟩
  rw [List.length_append,growth,units]
  have z : 0<count a.h a.h := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  omega

theorem quiet (p : ¬a.hit) : Silent (seed a) := by
  obtain ⟨_,q,k⟩ := negative p
  exact q.silent (endless _ k)

theorem accepts (a : Input) : Halts CTS.next target.marked (initial (seed a)) ↔ a.hit := by
  constructor
  · rintro ⟨j,z⟩;exact Classical.byContradiction (fun p => quiet p j z)
  intro p;exact ⟨_,(first p).2⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
