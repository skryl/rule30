import Rule30.CompassPilotPass

/-!
With no mark each one's next phase is its previous phase plus
the pass origin and twice its index among the ones, modulo three.
The complete phase list therefore returns after three passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Plan (pilot erase)
open Pulse (Word)

def add2 (q : P) : P := inc (inc q)

def times (n : Nat) : P := ⟨(2*n)%3,by omega⟩

def jump (q : P) (n : Nat) : P := q+times n

def rotate : P → List P → List P
  | _, [] => []
  | q, r::u => (q+r) :: rotate (add2 q) u

theorem size (q : P) (u : List P) : (rotate q u).length=u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons r u ih => rw [rotate,List.length_cons,ih,List.length_cons]

theorem zero (q : P) : jump q 0=q := by decide +revert

theorem following (q : P) (n : Nat) : jump q (n+1)=jump (add2 q) n := by
  apply Fin.ext
  simp only [jump,Fin.val_add,times,add2,inc,Plan.Target.inc]
  change (q.val+2*(n+1)%3)%3=(((q.val+1)%3+1)%3+2*n%3)%3
  omega

theorem count (q : P) (u : List P) :
    finish q (expand u)=jump q u.length := by
  induction u generalizing q with
  | nil => exact (zero q).symm
  | cons r u ih =>
    rw [List.length_cons,following,←ih]
    by_cases b : r=0 <;> simp [expand,duo,b,finish,add2]

theorem rotated (q : P) (u : List P) (h : 2∉u) : tags q (expand u)=rotate q u := by
  induction u generalizing q with
  | nil => rfl
  | cons r u ih =>
    simp only [List.mem_cons,not_or] at h
    rw [rotate,←ih _ h.2]
    have : r=0 ∨ r=1 := (by decide : ∀ p : P, 2≠p → p=0 ∨ p=1) r h.1
    rcases this with rfl|rfl
    · have g : ∀ q : P, q+0=q := by decide
      simp [expand,duo,g,tags,add2]
    have g : ∀ q : P, q+1=inc q := by decide
    simp [expand,duo,g,tags,add2]

theorem third (q s : P) (u : List P) :
    rotate (q+s+s) (rotate (q+s) (rotate q u))=u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    have f : ∀ q s : P, add2 (q+s)=add2 q+s := by decide
    have g : ∀ q s a : P, q+s+s+(q+s+(q+a))=a := by decide
    rw [rotate,rotate,rotate,g,f,f,ih]

abbrev Summary := P × List P
def go (z : Summary) : Summary := (jump z.1 z.2.length,rotate z.1 z.2)
def detects (z : Summary) := (2:P)∈z.2
def describe (q : P) (w : Word) : Summary := (finish q w,tags q w)
def picture (x : pilot.Frame) := describe x.q (erase x.cells)

theorem cycle (z : Summary) : go (go (go z))=z := by
  have e : ∀ q s : P, q+s+s+s=q := by decide
  rcases z with ⟨q,u⟩
  simp only [go,size,jump,e,third]

theorem report (x : pilot.Frame) : pilot.reports x ↔ detects (picture x) :=
  reads x.q x.cells

theorem map (x : pilot.Frame) (h : ¬pilot.reports x) :
    picture (pilot.advance x)=go (picture x) := by
  rw [report] at h
  change 2∉tags x.q (erase x.cells) at h
  obtain ⟨f,g⟩ := nextPass _ _ h
  simp only [picture,describe,Plan.Target.advance,f,g,go,count,rotated _ _ h]

end Rule30.Rotor.Front.Pair.Compass.Pilot
