import Rule30.WatchStaggerSeed

/-!
The timing bit is a count decision. At each of arbitrarily many
visits, its value determines whether the next three ticks consume
one complete block or leave the count unchanged.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store

def Depth (s : Row) (k : Nat) :=
  ∃ x, x%4096≠1992 ∧ ∀ i : Nat, s (1+↑i)=(pack k x).testBit i

private theorem order {s : Row} {j k : Nat} (u : Depth s j) (v : Depth s k) : k≤j := by
  obtain ⟨x,a,b⟩ := u
  obtain ⟨y,_,d⟩ := v
  have e : pack j x=pack k y := Nat.eq_of_testBit_eq (fun i => (b i).symm.trans (d i))
  apply Classical.byContradiction
  intro h
  have f := count k y (i:=j) (by omega)
  rw [←e,extract] at f
  exact a f

theorem Depth.unique {s : Row} {j k : Nat} (u : Depth s j) (v : Depth s k) : j=k :=
  Nat.le_antisymm (order v u) (order u v)

def remaining (k : Nat) (a : Bool) := k+(!a).toNat

variable {x : Nat} {a b c u v : Bool}

theorem Word.amount (h : Word x a u v) (k : Nat) :
    ∃ y, y%4096≠1992 ∧ act 2 (pack (k+1) x)=pack (remaining k a) y := by
  obtain ⟨_,p,q⟩ := h.remainder
  cases a
  · exact ⟨_,(q rfl).2,(carry h.signals.1 (k+1)).2⟩
  rw [combine k 1]
  exact ⟨act 2 (block x),by rw [p];decide,(carry (blank x) k).2⟩

def stamp (n : Nat) := 240+30*n

theorem journey (h : Has x a b c) (n k : Nat) :
    Gap (seed (k+n+8) x) (stamp n) (seed k (after (acquired x) n)) := by
  obtain ⟨p,q⟩ := h.drain n k
  have t := follow p
  rw [q,show 3*(10*(n+8))=stamp n by unfold stamp;omega] at t
  exact t

theorem first_report (h : Has x a b c) (d : Nat) :
    First (seed (d+8) x) (stamp d+3*(!a).toNat) := by
  have t := journey h d 0
  rw [Nat.zero_add] at t
  have w := h.begin.2.advance d
  cases a
  · have m := pulse w.signals.1
    exact (t.trans m).report ((gate _).mpr (w.remainder.2.2 rfl).1)
  exact t.report ((gate _).mpr w.signals.1)

def marker (k : Nat) : Int := 1+↑(12*k)
def lowSite (k : Nat) : Int := 23+↑(12*k)
def choice (k : Nat) : Int := 36+↑(12*k)
def highSite (k : Nat) (a : Bool) : Int := if a then choice k else 41+↑(12*k)

theorem Word.values {s : Row} {k : Nat} (h : Word x a u v)
    (p : ∀ i : Nat, s (1+↑i)=(pack k x).testBit i) :
    Depth s k ∧ s (marker k)=a ∧ s (lowSite k)=u ∧ s (highSite k a)=v ∧
      s (choice k)=(if a then v else u) := by
  have e (i : Nat) : s (1+↑(12*k+i))=x.testBit i := by
    rw [p,←Nat.testBit_shiftRight,extract]
  obtain ⟨m,n,o,q⟩ := h.signals
  refine ⟨⟨_,h.remainder.1,p⟩,(e 0).trans m,?_,?_,?_⟩
  · rw [show lowSite k=1+↑(12*k+22) by unfold lowSite;omega,e,n]
  · cases a
    · rw [show highSite k false=1+↑(12*k+40) by simp [highSite];omega,e]
      exact q
    rw [show highSite k true=1+↑(12*k+35) by simp [highSite,choice];omega,e]
    exact o
  rw [show choice k=1+↑(12*k+35) by unfold choice;omega,e,o]

theorem count_step (h : Has x a b c) (n k : Nat) :
    let s := seed (k+1+n+8) x
    let z := run s (stamp n)
    Depth z (k+1) ∧ z (marker (k+1))=a ∧
      Depth (run z 3) (remaining k (z (marker (k+1)))) := by
  have w := h.begin.2.advance n
  dsimp only
  rw [(journey h n (k+1)).eq]
  obtain ⟨p,q,_⟩ := w.values (k:=k+1) (right 0 _)
  refine ⟨p,q,?_⟩
  obtain ⟨y,j,t⟩ := w.amount k
  rw [seed,q,(pulse (show (pack (k+1) (after (acquired x) n)).testBit 0=false
    from blank _)).eq,t]
  exact ⟨y,j,right _ _⟩

end Rule30.Watched.Control.Twelve.Stagger
