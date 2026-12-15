import Rule30.ForwardLoomSeamStored

/-! Explicit observation window. The east scan below the endpoint
needs only the phase and two cells per frame. -/
namespace Rule30.ForwardLoom.Seam
open Watched.Control

def Front (a b : Rail) (n : Nat) := ∀i≤n,a i=b i

variable {a b : Rail} {m n : Nat}
theorem Front.shorter (g : Front a b n) (l : m≤n) : Front a b m :=
  fun i e => g i (Nat.le_trans e l)

theorem Front.down (g : Front a b (n+1)) : Front (pull a) (pull b) n := by
  intro i e
  cases i with
  | zero => rw [pull,pull,g _ (by omega),g _ (by omega)]
  | succ i => rw [pull,pull,g _ (by omega),g _ (by omega),g _ (by omega)]

theorem crop (g : Front a b (n+m)) : Front (drop a m) (drop b m) n := by
  induction m generalizing a b with
  | zero => exact g
  | succ m ih =>
    rw [drop,drop]
    exact ih g.down

theorem Front.done (g : Front a b 6) : more a=more b := crop (n:=0) g _ (by decide)

theorem Front.unread (g : Front a b (20*m+6)) : remaining a m=remaining b m := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    have z : Front (drop a 20) (drop b 20) (20*m+6) := by
      apply crop
      exact g.shorter (by omega)
    have k : drop a 4 0=drop b 4 0 :=
      crop (n:=0) (m:=4) (g.shorter (by omega)) _ (by decide)
    rw [remaining,remaining,(z.shorter (by omega)).done,k,ih z]

structure Samples (x y : Row) (t : Nat) : Prop where
  first : ∀u : Word,u.length<t/20 → x (site t u)=y (site t u)
  second : ∀u : Word,u.length<t/20 → x (testSite t u)=y (testSite t u)

variable {x y : Row} {t : Nat}

theorem Samples.hit (g : Samples x y t) (u : Word) (e : u.length<t/20) :
    probe x t u=probe y t u ∧ outside x t u=outside y t u := by
  rw [outside,outside,probe,probe,g.first _ e,g.second _ e]
  exact ⟨rfl,rfl⟩

theorem Samples.older (g : Samples x y t) (i : Nat) (e : i≤t/20) :
    history x t i=history y t i ∧ (history y t i).length=i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [history,history,a,(g.hit _ (by omega : (history y t i).length<t/20)).1,
      List.length_append,b,List.length_singleton]
    exact ⟨rfl,rfl⟩

theorem Samples.subset (g : Samples x y t) (i : Nat) (e : i≤t/20) :
    scan x t i=scan y t i ∧ (scan y t i).length≤i := by
  induction i with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨q,r⟩ := g.hit (scan y t i) (by omega)
    rw [scan,scan,a,q,r]
    refine ⟨rfl,?_⟩
    split
    · omega
    rw [List.length_append,List.length_singleton];omega

theorem window (a : extent x t) (b : extent y t) (l : t≤20*m) (p : x 2=y 2)
    (h : Front (west x) (west y) (20*m+6)) (g : Samples x y t) :
    decode x m=decode y m := by
  rw [decode,decode,(h.shorter (by omega)).done,read,read,p,h.unread,past,past,
    savedWord,savedWord,a.endAt l,b.endAt l,
    (g.older _ (Nat.le_refl _)).1,(g.subset _ (Nat.le_refl _)).1]

end Rule30.ForwardLoom.Seam
