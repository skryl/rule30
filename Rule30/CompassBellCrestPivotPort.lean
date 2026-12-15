import Rule30.CompassBellCrestPivotActual
import Rule30.HiddenTileTurnCode

/-!
A live selector arriving through an arbitrary run of middle pieces is
sufficient for the literal two-entry test. In the delayed case the
shared 26 low bits alone suffice, independent of the eastern suffix.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Port
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks)
open Turn (tip)

theorem late : ∀a b f,examine a b true f 26 0x1ca53f4=true := by
  decide +kernel

variable {x : Row} {a b s : Bool}

theorem lowBits (p : (tip true).On x (-14)) : Strip x (-14) 26 0x1ca53f4 := by
  apply (Balance.common (u:=51) (by decide) p).trim (by decide)
  decide +kernel

theorem control (h : Ready x a b) (p : (tip s).On x (-14)) (l r f : Bool) :
    Outcome (change x l r f) 0 (answer (a ^^ l) (b ^^ r) (s ^^ f))
      (due (a ^^ l) (b ^^ r) s f) := by
  cases s with
  | false => exact Pivot.control (s:=false) h p l r f
  | true =>
    have c := changed h l r f
    apply probe_sound c.1 (start c (shift (lowBits p) l r f))
    · rw [Nat.zero_add];exact bound _ _ _ _
    exact late _ _ _

theorem source (h : Ready x a b) (p : (tip s).On x (-14)) :
    x (-28)=(!a) ∧ x (-21)=b ∧ x (-9)=s := by
  cases s with
  | false => exact Pivot.source (s:=false) h p
  | true =>
    obtain ⟨f,g⟩ := Pivot.read a b
    exact ⟨(h.2 36 (by decide)).trans f,(h.2 43 (by decide)).trans g,
      ((lowBits p) 5 (by decide)).trans (by decide +kernel)⟩

set_option maxHeartbeats 5000000 in
theorem misses : ∀ u : Fin 68, ∀ r : Fin 6, 10*r.val+u.val<57 →
    (r.val=0 → u.val<51) →
    ¬∀ i : Fin 6,
      (if 51+i.val<10*r.val+u.val then
        (body middle u.val).testBit (129+i.val-(10*r.val+u.val))
      else
        (table middle u.val).low.testBit (51+i.val-(10*r.val+u.val)))=
      mark.testBit i.val := by decide +kernel

theorem middleClear {x : Row} {j : Int} {m t : Nat}
    (h : Hot x j (blanks m)) (ht : t+17<68*m) :
    ¬Strip (frame x t) (j-10*↑m-↑t-17) 6 mark := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [blanks,List.replicate_succ] at h
    by_cases e : 68≤t
    · have w := ih h.next (t:=t-68) (by omega)
      rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
        show j-↑(span middle)-10*↑m-↑(t-68)-17=j-10*↑(m+1)-↑t-17 by
          change j-78-10*↑m-↑(t-68)-17=j-10*↑(m+1)-↑t-17;omega] at w
      exact w
    obtain ⟨c,g⟩ := h.strip t (by change t≤68;omega)
    change Cold (frame x t) (j-78) (0+t) (blanks m) at c
    rw [Nat.zero_add] at c
    by_cases far : 57≤10*m+t
    · exact clear c _ (by rw [(Balance.plain _).1];omega) (by omega)
    have high := Balance.common (Nat.lt_of_not_ge e) g
    intro fired
    apply misses ⟨t,by omega⟩ ⟨m,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    intro i
    dsimp only
    have l := i.isLt
    have a := fired i.val l
    rw [←a]
    split
    · have low : Strip (frame x t) (j-78-78) 78 (body middle t) := by
        cases m with
        | zero => omega
        | succ m =>
          rw [blanks,List.replicate_succ,Cold] at c
          exact c.1
      have s := low (129+i.val-(10*m+t)) (by omega)
      rw [show j-78-78+↑(129+i.val-(10*m+t))=j-10*↑(m+1)-↑t-17+↑i.val by omega] at s
      exact s.symm
    have s := high (51+i.val-(10*m+t)) (by omega)
    rw [show j-↑(span middle)+↑(51+i.val-(10*m+t))=j-10*↑(m+1)-↑t-17+↑i.val by
      change j-78+↑(51+i.val-(10*m+t))=j-10*↑(m+1)-↑t-17+↑i.val;omega] at s
    exact s.symm

end Rule30.HiddenTile.Difference.Pivot.Port
