import Rule30.QuickLibrarySealCard

/-!
Iteration of the physical return on the three-cell switch and its
fourth record. The two instructions either preserve all four or flip
the addressed record and test equality in the fourth record.
-/
namespace Rule30.Quick.Seven.Library.Seal.Card
open Braid

def row (x : Row) (m : Nat) := moving x (4608*m)

theorem first (x : Row) : row x 0=x := by simp [row]

theorem after (x : Row) (m : Nat) : row x (m+1)=moving (row x m) 4608 := by
  rw [row,row,Nat.mul_succ,moving_add]

theorem sample (x : Row) (m t : Nat) : moving (row x m) t=moving x (4608*m+t) :=
  (moving_add _ _ _).symm

variable {x : Row} {i j : Bool}

theorem Ready.all (g : Ready x i j) (m : Nat) : Ready (row x m) i j := by
  induction m with
  | zero => rwa [first]
  | succ m ih => rw [after]; exact ih.returns

theorem Ready.every (g : Ready x i j) (m : Nat) :
    let y := row x m
    let v := read (moving y 6) 0
    v=flip (read y 0) ∧
    moving y 95 1=enable i j ∧
    read (row x (m+1)) 0=(if enable i j then v else read y 0) ∧
    raw (row x (m+1))=fourth i j (read y 0) (raw y) := by
  have a := (g.all m).issue
  dsimp only
  rw [after,a.1]
  exact ⟨rfl,a.2.2.2.2.2.2,(g.all m).commit⟩

private theorem record_pair (v : Bits) (b : Bool) (a : v.1=false) : fourth false true (flip v) b=
      (b ^^ ((flip v).2.1 ^^ (flip (flip v)).2.2)) := by
    rcases v with ⟨c,d,e⟩; cases c <;> cases d <;> cases e <;> cases b <;> simp [fourth,enable,flip] at a ⊢

/-- With the first address low, the old fourth record changes
unconditionally and the new middle bit is read by the following
command. That command compares it to the just-written third bit. -/
theorem Ready.pair (g : Ready x false true) (a : (read x 0).1=false) :
    let y := row x 1
    let z := row x 2
    let firstWrite := read (moving x 6) 0
    let nextWrite := read (moving y 6) 0
    read y 0=firstWrite ∧ raw y=(!raw x) ∧
    read z 0=nextWrite ∧ raw z=(raw y ^^ (firstWrite.2.1 ^^ nextWrite.2.2)) := by
  have b := g.every 0
  have c := g.every 1
  dsimp only at *
  rw [Card.first] at b
  obtain ⟨k,_,d,e⟩ := b
  obtain ⟨w,_,f,h⟩ := c
  refine ⟨d,?_,f,?_⟩
  · rw [e,fourth,a]; simp [enable]
  change read (row x 1) 0=read (moving x 6) 0 at d
  rw [h,w,d,k]
  exact record_pair _ _ a

theorem initial_patch (i j : Bool) (a : Bits) (d : Bool) : Patch (initial i j a d) (-3) 16 := by
  refine ⟨?_,(initial_ready _ _ _ _).above,?_⟩
  · intro k hk
    unfold initial put
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact if_neg (by omega)
  intro eq
  have b := initial_ready i j a d 3 (by decide)
  have z (i j : Bool) : right i j 3≠plate 3 := by decide +revert +kernel
  rw [eq] at b
  exact z _ _ b.symm

theorem initial_ends (i j : Bool) (a : Bits) (d : Bool) (k : Int) :
    (k< -3 ∨ 16<k) → initial i j a d k=plate k := by
  rintro (h|h)
  · exact (initial_patch _ _ _ _).low k h
  exact (initial_patch _ _ _ _).high k h

end Rule30.Quick.Seven.Library.Seal.Card
