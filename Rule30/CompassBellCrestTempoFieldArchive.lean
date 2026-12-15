import Rule30.CompassBellCrestTempoFieldNew

/-!
An intervention experiment on alternate rounds. Each comparison
remains in the valid family and all selected sites share a single
later snapshot. There are no edits in the ordinary computation.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Archive
open Restart (Bits)

def mark (x : Row) (j : Int) (b : Bool) : Row :=
  if b then Five.Stock.flip x j else x

def issue (x : Row) (j : Int) (b : Bool) := step (mark (run x 7) (j-1) b)
def again (x : Row) (j : Int) (b : Bool) := run (issue x j b) 8

def sweep (f : Row → Int → Bool → Row) : Row → Int → Bits → Row
  | x,_,[] => x
  | x,j,b::bs => sweep f (f x j b) (j-2) bs

def snapshot := sweep again

theorem empty (x : Row) (j : Int) : snapshot x j []=x := by rw [snapshot,sweep]
theorem more (x : Row) (j : Int) (b : Bool) (bs : Bits) :
    snapshot x j (b::bs)=snapshot (again x j b) (j-2) bs := by
  rw [snapshot,sweep]

variable {x : Row} {j : Int} {b : Bool} {bs cs : Bits}

theorem written (p : Valid x j) (b : Bool) :
    issue x j b=mark (run x 8) j b ∧ Run (issue x j b) (j-1) := by
  cases b
  · exact ⟨rfl,p.1.1.restored⟩
  exact ⟨p.only,p.continues⟩

theorem repeated (p : Valid x j) (b : Bool) : Valid (again x j b) (j-2) := by
  rw [show j-2=j-1-1 by omega]
  exact (written p b).2.1.valid

theorem ready (p : Valid x j) (bs : Bits) :
    Valid (snapshot x j bs) (j-2*↑bs.length) := by
  induction bs generalizing x j with
  | nil => simpa only [empty,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using p
  | cons a as ih =>
    rw [more,List.length_cons,show j-2*↑(as.length+1)=j-2-2*↑as.length by omega]
    exact ih (repeated p a)

theorem ordinary (x : Row) (j : Int) (n : Nat) :
    snapshot x j (List.replicate n false)=run x (16*n) := by
  induction n generalizing x j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,more,ih,show 16*(n+1)=8+8+16*n by omega,run_add,run_add]
    rfl

def elapsed (bs : Bits) := 16*bs.length

theorem carry (p : Valid x j) (bs : Bits) (t : Nat) (i : Int) (l : j-8<i) :
    run (snapshot x j bs) t (i+↑(elapsed bs+t))=
      run x (elapsed bs+t) (i+↑(elapsed bs+t)) := by
  induction bs generalizing x j i with
  | nil => simp only [elapsed,List.length_nil,Nat.mul_zero,Nat.zero_add,empty]
  | cons b bs ih =>
    have e : elapsed (b::bs)+t=8+(8+(elapsed bs+t)) := by
      unfold elapsed;rw [List.length_cons];omega
    rw [more,e,show i+↑(8+(8+(elapsed bs+t)))=i+16+↑(elapsed bs+t) by omega,
      ih (repeated p b) (i+16) (by omega),again,(written p b).1,←run_add,
      show i+16+↑(elapsed bs+t)=i+8+↑(8+(elapsed bs+t)) by omega]
    rw [run_add x]
    cases b
    · rfl
    exact (forever (run x 8) j _).2 _ (by omega)

def site (j : Int) (k t i : Nat) : Int := j+↑(16*k+t)-8-18*↑i

theorem first (p : Valid x j) (b : Bool) (bs : Bits) (t : Nat) :
    run (snapshot x j (b::bs)) t (site j (b::bs).length t 0)=
      (b ^^ run x (elapsed (b::bs)+t) (site j (b::bs).length t 0)) := by
  have e : elapsed (b::bs)+t=8+(8+(elapsed bs+t)) := by
    unfold elapsed;rw [List.length_cons];omega
  rw [more,show site j (b::bs).length t 0=j+8+↑(elapsed bs+t) by
    unfold site elapsed;rw [List.length_cons];omega,
    carry (repeated p b) bs t (j+8) (by omega),again,(written p b).1,←run_add,e,
    show j+8+↑(elapsed bs+t)=j+↑(8+(elapsed bs+t)) by omega,run_add x]
  cases b
  · simp [mark]
  simpa only [mark,↓reduceIte,Bool.true_xor] using (forever (run x 8) j (8+(elapsed bs+t))).1

theorem distinct (p : Valid x j) (t : Nat) (same : bs.length=cs.length)
    (e : ∀i<bs.length,run (snapshot x j bs) t (site j bs.length t i)=
      run (snapshot x j cs) t (site j cs.length t i)) : bs=cs := by
  induction bs generalizing x j cs with
  | nil => exact (List.eq_nil_of_length_eq_zero same.symm).symm
  | cons b bs ih =>
    cases cs with
    | nil => simp at same
    | cons c cs =>
      have g := e 0 (by simp)
      rw [first p,first p,elapsed,elapsed,same] at g
      have h : b=c := by
        cases b <;> cases c <;> simp at g ⊢
      subst c
      rw [List.cons.injEq]
      refine ⟨rfl,ih (repeated p b) (by simpa using same) ?_⟩
      intro i hi
      have r := e (i+1) (by simpa using hi)
      have a (h : Bits) : site j (b::h).length t (i+1)=site (j-2) h.length t i := by
        unfold site;rw [List.length_cons];omega
      rwa [more,more,a,a] at r

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Archive
