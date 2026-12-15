import Rule30.WatchHeadCanalStemTable

/-! Compose finite sequences of genuine nonempty, unmarked
commands. The endpoint is left open for a later mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)

structure Batch {p : Nat} {v : Word} (x : CTS.Config (prog p v)) (r : Nat) (y : CTS.Config (prog p v)) : Prop where
  endAt : iterateSource CTS.next x r=y
  live : ∀ i<r, ¬CTS.halted (iterateSource CTS.next x i) ∧
    ¬(goal p v).marked (iterateSource CTS.next x i)

namespace Batch
variable {p : Nat} {v : Word} {x y z : CTS.Config (prog p v)} {r s : Nat}

theorem empty (x : CTS.Config (prog p v)) : Batch x 0 x := ⟨rfl,by intro i h;omega⟩

theorem chain (h : Batch x r y) (q : Batch y s z) : Batch x (r+s) z := by
  constructor
  · rw [Latch.Scan.add,h.endAt,q.endAt]
  intro i l
  by_cases a : i<r
  · exact h.live i a
  rw [show i=r+(i-r) by omega,Latch.Scan.add,h.endAt]
  exact q.live _ (by omega)

theorem absent (h : Batch x r y) (g : CTS.halted y) :
    ¬Halts CTS.next (goal p v).marked x := by
  rintro ⟨i,hp⟩
  by_cases l : i<r
  · exact (h.live i l).2 hp
  rw [show i=r+(i-r) by omega,Latch.Scan.add,h.endAt] at hp
  exact Queue.silent (p:=goal p v) g _ hp

theorem found (h : Batch x r y) (g : (goal p v).marked y) :
    (goal p v).marked (iterateSource CTS.next x r) ∧
    ∀ i<r, ¬(goal p v).marked (iterateSource CTS.next x i) :=
  ⟨h.endAt.symm ▸ g,fun i l => (h.live i l).2⟩

end Batch

def label (b e : Bool) : Word := [false,b,false,e]

def view {p : Nat} {v : Word} (s : CTS.Config (prog p v)) :=
  s.tape.head?.isSome && !(s.phase.val == 3 && s.tape.head? == some true)

theorem decode {p : Nat} {v : Word} {s : CTS.Config (prog p v)} (h : view s=true) :
    ¬CTS.halted s ∧ ¬(goal p v).marked s := by
  constructor
  · intro p
    rw [view,show s.tape=[] from p] at h
    contradiction
  rintro ⟨p,q⟩
  have u : s.phase.val=3 := congrArg Fin.val p
  rw [view,u,q] at h
  contradiction

theorem start (p : Nat) (v : Word) (a : Bool) :
    Batch (source p v a false true) 3 (onThree p v v) := by
  constructor
  · cases a <;> rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with k|k|k <;> rw [k] <;>
    cases a <;> exact decode rfl

theorem four (p : Nat) (v w : Word) (b e : Bool) :
    Batch (onThree p v (label b e++w)) 4 (onThree p v (w++if e then v else [])) := by
  constructor
  · cases b <;> cases e <;> simp [iterateSource,CTS.next,prog,onThree,label,List.append_assoc] <;> rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with k|k|k|k <;> rw [k] <;>
    cases b <;> cases e <;> apply decode <;> simp [view,iterateSource,CTS.next,prog,onThree,label,List.append_assoc] <;> decide

def many (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w++many w n

theorem join (w : Word) (i j : Nat) : many w i++many w j=many w (i+j) := by
  induction i with
  | zero => simp [many]
  | succ i h =>
    rw [Nat.succ_add,many,many,List.append_assoc,h]

theorem right (w : Word) (i : Nat) : many w i++w=many w (i+1) := by
  simpa [many] using join w i 1

theorem multiple (p : Nat) (v w : Word) (b e : Bool) (i : Nat) :
    Batch (onThree p v (many (label b e) i++w)) (4*i)
      (onThree p v (w++many (if e then v else []) i)) := by
  induction i generalizing w with
  | zero => simp [many,Batch.empty]
  | succ i ih =>
    rw [many,List.append_assoc]
    have h := (four p v (many (label b e) i++w) b e)
    rw [List.append_assoc] at h
    have u := h.chain (ih _)
    rw [List.append_assoc] at u
    rw [show 4*(i+1)=4+4*i by omega,many]
    exact u

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
