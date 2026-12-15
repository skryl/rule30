import Rule30.QuickStopApertureLabels
import Rule30.QuickStopApertureScan

/-! The interior graph restricts every command reading on the true orbit.
The visible word packs sites 1 through 23, least significant site first. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

def seen (x : Row) (k : Nat) := low (run x (11*k))%8388608

def Language (x : Row) (k n : Nat) (s : Nat → Nat) :=
  (∀ j,j≤n → s j<12 ∧ seen x (k+j)=key (simple (s j))) ∧
    ∀ j,j<n → (after (s j)).testBit (s (j+1))=true

private theorem subset {a b i : Nat} (l : a &&& b=a) (g : a.testBit i=true) :
    b.testBit i=true := by
  have e := congrArg (fun z : Nat => z.testBit i) l
  dsimp only at e
  rw [Nat.testBit_and,g,Bool.true_and] at e
  exact e

variable {x : Row} {k n r t : Nat}

theorem allows (a : Armed x) (q : Quiet x r) (l : 80≤k) (u : 11*(k+n)+878≤r) :
    ∃ s,Language x k n s := by
  obtain ⟨f,p⟩ := wide a q
  let code (j : Nat) := color (f (11*(k+j)))
  have label (j : Nat) (d : j≤n) :
      code j<12 ∧ (mask (f (11*(k+j)))).testBit (code j)=true ∧
      seen x (k+j)=key (simple (code j)) := by
    have y := (p (11*(k+j)) (by omega) (by omega)).1
    obtain ⟨v,e,w⟩ := (validColor y.lt).1 (by rw [y.phase];omega)
    exact ⟨v,e,(y.bits.equal (d:=23) (by decide) (by decide)).trans w⟩
  have back (t z : Nat) (b : 878≤t) (e : t+1+878≤r)
      (m : (mask (f (t+1))).testBit z=true) :
      (if t%11=0 then after (color (f t)) else mask (f t)).testBit z=true := by
    obtain ⟨h,d⟩ := p t b (by omega)
    have y := (validColor h.lt).2 (outside graph33 x t)
    rw [d e,h.phase] at y
    exact subset (y (p (t+1) (by omega) e).1.lt) m
  refine ⟨code,fun j d => ⟨(label j d).1,(label j d).2.2⟩,?_⟩
  intro j d
  let t := 11*(k+j)
  have m (i : Nat) (e : i≤10) :
      (mask (f (t+(11-i)))).testBit (code (j+1))=true := by
    induction i with
    | zero =>
      rw [show t+(11-0)=11*(k+(j+1)) by unfold t;omega]
      exact (label (j+1) d).2.1
    | succ i ih =>
      have v := ih (by omega)
      rw [show t+(11-i)=t+(11-(i+1))+1 by omega] at v
      have z := back _ _ (by unfold t;omega) (by unfold t;omega) v
      rwa [if_neg (by unfold t;omega)] at z
  have v := back t (code (j+1)) (by unfold t;omega) (by unfold t;omega) (m 10 (by decide))
  rw [if_pos (by unfold t;omega)] at v
  exact v

end Rule30.Quick.Stop.Free.Port.Aperture
