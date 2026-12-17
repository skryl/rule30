import Rule30.BobbinWheelPhysical

/-! An arbitrary right suffix cannot affect earlier lineages at
corresponding sweep boundaries without a change of phase. A
multiple-of-five suffix with every fifth cell low is sufficient
for this isolation forever. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def stamp (x : Word) (j : Nat) : Nat → Nat
  | 0 => j
  | k+1 => stamp x j k+(line source x (stamp x j k)).length

def protectedAt (x : Word) (j : Nat) (v : Page) (k : Nat) :=
  let t := stamp x j k
  let y := rotate v k
  (∃u,line source x t=enc y++u) ∧
  Tally.writes x t (positions y) (digits y)

variable {x u : Word} {v w : Page} {j k : Nat}

theorem shield (q : line source x j=enc v++u)
    (g : ∀i≤k,phase (stamp x j i)=4) : protectedAt x j v k := by
  induction k with
  | zero =>
    exact ⟨⟨u,q⟩,Tally.writePage (g 0 (by omega)) q (Tally.wider (known v) _) (distinct _ _)⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := (ih (fun i m => g i (by omega))).1
    have e := step (rotate v k)
    have y := Fifo.produced x (stamp x j k)
    rw [Fifo.read,g k (by omega),h,scan.append,e.1] at y
    have b : line source x (stamp x j (k+1))=enc (rotate v (k+1))++Tally.out 4 z := by
      rw [stamp,h,y,rotate,←e.2]
      exact List.flatMap_append
    exact ⟨⟨_,b⟩,Tally.writePage (g (k+1) (by omega)) b
      (Tally.wider (known _) _) (distinct _ _)⟩

theorem requiresShift (q : line source x j=enc v++u) (h : ¬protectedAt x j v k) :
    ∃i≤k,phase (stamp x j i)≠4 := by
  apply Classical.byContradiction
  intro f
  exact h (shield q (fun i l => Classical.byContradiction (fun t => f ⟨i,l,t⟩)))

theorem closed (g : phase j=4) (q : line source x j=enc v) (k : Nat) :
    phase (stamp x j k)=4 ∧ line source x (stamp x j k)=enc (rotate v k) := by
  induction k with
  | zero => exact ⟨g,q⟩
  | succ k ih =>
    rw [stamp,ih.2]
    exact advance ih.1 ih.2 (step _)

theorem safe (g : phase j=4) (q : line source x j=enc v++u)
    (h : Maps u (enc w)) (k : Nat) : protectedAt x j v k := by
  have f := advance g q (Weft.joined (step v) h)
  have a : line source x (stamp x j 1)=enc (shift v++w) := by
    rw [stamp,stamp,q,enc,enc,List.flatMap_append]
    exact f.2
  have b : phase (stamp x j 1)=4 := by rw [stamp,stamp,q];exact f.1
  have p (n : Nat) : stamp x j (n+1)=stamp x (stamp x j 1) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stamp,ih,←stamp]
  refine shield q ?_
  intro i _
  cases i with
  | zero => exact g
  | succ i => rw [p];exact (closed b a i).1

abbrev Unit := Fin 4 → Bool
def chunk (f : Unit) : Word := [f 0,f 1,f 2,f 3,false]

theorem allow (p : List Unit) : ∃w,Maps (p.flatMap chunk) (enc w) := by
  induction p with
  | nil => exact ⟨[],⟨rfl,rfl⟩⟩
  | cons f p ih =>
    obtain ⟨w,a⟩ := ih
    let v := scan 4 (chunk f)
    have h : v.write=4 ∧ 3∉v.ones := by
      dsimp only [v,chunk]
      cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide
    have b : Maps (chunk f) (enc (v.ones.map Alphabet.convert)) :=
      ⟨h.1,Alphabet.blocks _ h.2⟩
    refine ⟨v.ones.map Alphabet.convert++w,?_⟩
    rw [enc,List.flatMap_append]
    exact Weft.joined b a

theorem isolated (g : phase j=4) (p : List Unit)
    (q : line source x j=enc v++p.flatMap chunk) (k : Nat) : protectedAt x j v k := by
  obtain ⟨_,h⟩ := allow p
  exact safe g q h k

theorem replaced (g : phase j=4) {a : Word} (h : a.length=w.length)
    (q : line source x j=enc v++patch (enc w) (positions w) a) (k : Nat) :
    protectedAt x j v k := safe g q (change h) k


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
