import Rule30.BlankCodeTest

/-! A finite carry cycle covers all possible blank gaps. -/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Back

theorem blanks (k l z : Nat) :
    scan 7 0 (k+l) z=scan 7 0 k (scan 7 0 l z) := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    rw [←Nat.add_assoc,scan,show scan 7 0 (l+1) z=scan 7 0 l (enter 7 ((0:Nat).testBit l) z) from rfl,Nat.zero_testBit,Nat.zero_testBit,ih]

theorem rejected (i : Fin 3) (j : Fin 8) (g : Nat) :
    close (candidate i j) g ≠ 0 := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases l : g<20
    · exact excluded i j ⟨g,l⟩
    have r := ih (g-6) (by omega)
    unfold close at r ⊢
    rw [show g-6=g-20+14 by omega,blanks (g-20) 14] at r
    rw [show g=g-20+20 by omega,blanks (g-20) 20,cycle i j]
    exact r

theorem pair (f : Whole x b c) (g n w t : Nat)
    (a : ∀j : Nat,j<n → w.testBit j=run x t (b-↑t+↑j))
    (fin : c+↑t≤b-↑t+↑n+↑g+↑n-1)
    (off : ∀j : Nat,j<g → run x t (b-↑t+↑n+↑j)=false)
    (same : ∀j : Nat,j<n → run x t (b-↑t+↑n+↑g+↑j)=run x t (b-↑t+↑j)) :
    scan t w n (scan t 0 g (scan t w n 0))=0 := by
  have r := scanned (i:=b-↑t+↑n+↑g) (n:=n) (x:=x) (t:=t)
    w (fun j d => (a _ d).trans (same _ d).symm)
  rw [right f fin] at r
  have mid := scanned (i:=b-↑t+↑n) (n:=g) (x:=x) (t:=t)
    0 (fun j d => by rw [off _ d,Nat.zero_testBit])
  have l := scanned (i:=b-↑t) (n:=n) (x:=x) (t:=t) w a
  exact (congrArg (scan t w n) ((congrArg (scan t 0 g) r).trans mid)).trans
    (l.trans (left f.first (i:=b-↑t-1) (t:=t) (by omega)))

/-- At tick seven the entire output cannot consist of two copies
of a single eleven-bit word separated by an arbitrary blank gap. -/
theorem no_pair (f : Whole x b c) (g : Nat)
    (fin : c+7≤b-7+11+↑g+10)
    (off : ∀j : Nat,j<g → run x 7 (b-7+11+↑j)=false)
    (same : ∀j : Nat,j<11 → run x 7 (b-7+11+↑g+↑j)=run x 7 (b-7+↑j)) : False := by
  obtain ⟨u,v,m⟩ := edge7 f.first
  let w := candidate u v
  have a (j : Nat) (l : j<11) : w.testBit j=run x 7 (b-7+↑j) := by
    rw [←word_bit (run x 7) (b-7) l,m]
  exact rejected u v g (pair f g 11 w 7 a (by omega) off same)

end Back

end Rule30.BlankCode
