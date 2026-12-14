import Rule30.TransitSyncWall
import Rule30.Center

/-!
The first 6,144 cells behind a moving left edge synchronize with the
same cyclic strip up to phase. This holds for all choices of the
initial right half-line.
-/
namespace Rule30.Transit.Sync
open Center (Edge)

def Fit (x : Row) (a : Int) (t p n : Nat) :=
  ∀ i<n, run x t (a-t+i) = (wall p).testBit i

variable {x : Row} {a : Int} {t p n i : Nat}

private theorem upgrade (e : Edge x a) (h : Fit x a t p n) (lt : i<width)
    (le : i≤n) (s : i<n ∨ (wall p).testBit (i-1)=true) :
    run x (t+1) (a-↑(t+1:Nat)+i) = (wall (p+1)).testBit i := by
  match i with
  | 0 =>
    simpa only [Int.ofNat_zero,Int.add_zero,high] using (e.after (t+1)).1
  | 1 =>
    rw [one,run,step,localRule,
      (e.after t).2 (a-↑(t+1:Nat)+↑(1:Nat)-1) (by omega),
      show a-↑(t+1:Nat)+↑(1:Nat)=a-t by omega,(e.after t).1]
    simp
  | i+2 =>
    rw [column _ lt,run,step,localRule,localRule,
      show a-↑(t+1:Nat)+↑(i+2:Nat)-1=a-t+i by omega,h _ (by omega),
      show a-↑(t+1:Nat)+↑(i+2:Nat)=a-t+↑(i+1:Nat) by omega,
      show a-t+↑(i+1:Nat)+1=a-t+↑(i+2:Nat) by omega,h _ (by omega : i+1<n)]
    rcases s with v | u
    · rw [h _ v]
    rw [show i+2-1=i+1 by omega] at u
    simp only [u,Bool.true_or]

theorem Fit.step (h : Fit x a t p n) (e : Edge x a) (b : n≤width) :
    Fit x a (t+1) (p+1) n :=
  fun _ lt => upgrade e h (by omega) (by omega) (.inl lt)

theorem Fit.after (h : Fit x a t p n) (e : Edge x a) (b : n≤width) (d : Nat) :
    Fit x a (t+d) (p+d) n := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.step e b

private theorem Fit.force (h : Fit x a t p (n+1)) (e : Edge x a) (b : n+2≤width)
    (hit : (wall p).testBit n=true) :
    Fit x a (t+1) (p+1) (n+2) := by
  intro i lt
  apply upgrade e h (by omega) (by omega)
  by_cases j : i=n+1
  · right;simpa only [j,Nat.add_sub_cancel] using hit
  left;omega

private theorem Fit.extend (h : Fit x a t p n) {d : Nat} (f : free n d) :
    ∃ q, Fit x a t q (n+1) := by
  by_cases v : run x t (a-t+n) = (wall p).testBit n
  · refine ⟨p,fun i lt => ?_⟩
    by_cases k : i=n
    · subst i;exact v
    exact h i (by omega)
  refine ⟨p+d,fun i lt => ?_⟩
  have w := f.shift p (show i≤n by omega)
  by_cases k : i=n
  · subst i
    rw [decide_eq_true rfl] at w
    exact (show ∀ a b c : Bool, a≠b → (c ^^ b)=true → a=c by decide) _ _ _ v w
  rw [decide_eq_false (Ne.symm k)] at w
  rw [h i (by omega)]
  exact (show ∀ a b : Bool, (b ^^ a)=false → a=b by decide) _ _ w

theorem align (e : Edge x a) (b : n+1≤width) :
    ∃ p, Fit x a (16*n) p (n+1) := by
  induction n with
  | zero =>
    refine ⟨0,fun i lt => ?_⟩
    rw [show i=0 by omega,high,Nat.mul_zero,run]
    simpa using e.1
  | succ n ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    rcases alternative p (show n<width by omega) with ⟨d,u,v⟩ | ⟨d,f⟩
    · have q := ((h.after e (by omega) d).force e b v).after e b (16-(d+1))
      rw [show 16*n+d+1+(16-(d+1))=16*(n+1) by omega] at q
      exact ⟨_,q⟩
    obtain ⟨q,y⟩ := h.extend f
    rw [Nat.mul_succ]
    exact ⟨q+16,y.after e b 16⟩

theorem synchronized (e : Edge x a) (b : 98304≤t) :
    ∃ p, Fit x a t p width := by
  obtain ⟨p,h⟩ := align (n:=6143) e (by decide)
  have q := h.after e (by decide) (t-16*6143)
  rw [show 16*6143+(t-16*6143)=t by omega] at q
  exact ⟨_,q⟩

end Rule30.Transit.Sync
