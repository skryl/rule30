import Rule30.HiddenTileRestartQuiet

/-!
The inverse on a half-line works for any chosen sequence of
upper pairs and any target row. Its use in this construction
requires a separate proof of each pair in an unedited orbit.
-/
namespace Rule30.HiddenTile.Restart
open Ruler (frame)
open Station (prepend four)

def ladder (q : Nat) (y : Nat → Bool) : Nat → Bool × Bool
  | 0 => (q.testBit 0,q.testBit 1)
  | i+1 => prepend (ladder q y i) (y i)

def rewind (c : Nat → Nat) (t : Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0, y => y
  | u+1, y => fun i => (ladder (c t) (rewind c (t+1) u y) (i+1)).1

def under (c : Nat → Nat) (j : Int) (d : Nat) (y : Row) : Row :=
  fun i => rewind c 0 d (fun r => y (j-↑r-1)) (j-↑d-i-1).toNat

theorem recover {x : Row} {j : Int} {t q : Nat} {y : Nat → Bool}
    (c : Strip (frame x t) j 2 (q))
    (h : ∀ i : Nat, frame x t (j-↑i-1)=(ladder q y (i+1)).1) (i : Nat) :
    frame x (t+1) (j-↑i-1)=y i := by
  have a := c 0 (by decide)
  have b := c 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at a b
  have g : (frame x t (j-↑i) || frame x t (j-↑i+1))=
      ((ladder q y i).1 || (ladder q y i).2) := by
    cases i with
    | zero => rw [Int.natCast_zero,Int.sub_zero,a,b];rfl
    | succ i =>
      rw [show j-↑(i+1)+1=j-↑i by omega,show j-↑(i+1)=j-↑i-1 by omega,h]
      have z : frame x t (j-↑i)=(ladder q y i).1 := by
        cases i with
        | zero => simpa only [Int.natCast_zero,Int.sub_zero] using a
        | succ i => rw [show j-↑(i+1)=j-↑i-1 by omega,h]
      rw [z]
      rfl
  rw [HiddenTile.advance,show j-↑i-1+1=j-↑i by omega,show j-↑i-1+2=j-↑i+1 by omega,h,localRule,g]
  simp [ladder,prepend]

theorem tail (t u i : Nat) {a : Int} {d : Nat} {y : Nat → Bool} {c : Nat → Nat}
    (bar : ∀ i : Nat, d≤i → y i=decide ((a-↑i)%2=0)) (hi : d+3*u≤i) :
    rewind c t u y i=decide ((a-↑(i+u))%2=0) := by
  induction u generalizing i t with
  | zero =>
    exact bar i (by omega)
  | succ u ih =>
    let j := i-3
    have l : d+3*u≤j := by unfold j;omega
    have h : i=j+3 := by unfold j;omega
    let z := rewind c (t+1) u y
    let b := decide ((a-↑(j+u))%2=0)
    have f : z j=b := ih _ _ l
    have d1 : z (j+1)=(!b) := by
      unfold z b
      rw [ih _ _ (by omega)]
      by_cases e : (a-↑(j+u))%2=0
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    have g : z (j+2)=b := by
      unfold z b
      rw [ih _ _ (by omega),show (a-↑(j+2+u))%2=(a-↑(j+u))%2 by omega]
    have e : z (j+3)=(!b) := by
      unfold z
      rw [ih _ _ (by omega),show (a-↑(j+3+u))%2=(a-↑(j+1+u))%2 by omega,← ih (t+1) (j+1) (by omega)]
      exact d1
    change (ladder (c t) z (i+1)).1=_
    rw [h,ladder,ladder,ladder,ladder,e,g,d1,f,four]
    unfold b
    rw [show (a-↑(j+3+(u+1)))%2=(a-↑(j+u))%2 by omega]


def Past (y : Row) (b : Int) := ∀ i, i<b → y i=decide (i%2=0)

theorem Past.underneath {y : Row} {b j : Int} (h : Past y b) (l : b≤j)
    (c : Nat → Nat) (d : Nat) : Past (under c j d y) (b-4*↑d) := by
  intro i hi
  rw [under,tail (a:=j-1) (d:=(j-b).toNat) _ _ _ (by
    intro r hr
    rw [h _ (by omega),show j-↑r-1=j-1-↑r by omega]) (by omega),
    show j-1-↑((j-↑d-i-1).toNat+d)=i by omega]

theorem realized {x y : Row} {j : Int} {d t : Nat} {c : Nat → Nat}
    (l : ∀ i, i<j-↑d → run x t i=under c j d y i)
    (g : ∀ r, r<d → Strip (frame x (t+r)) (j-↑d-↑t) 2 (c r)) :
    ∀ i, i<j → run x (t+d) i=y i := by
  let z := fun r : Nat => y (j-↑r-1)
  have trace (r u : Nat) (e : r+u=d) :
      ∀ i : Nat, frame x (t+r) (j-↑d-↑t-↑i-1)=rewind c r u z i := by
    induction r generalizing u with
    | zero =>
      intro i
      rw [Nat.add_zero,frame,show j-↑d-↑t-↑i-1+↑t=j-↑d-↑i-1 by omega,
        l _ (by omega),under,show (j-↑d-(j-↑d-↑i-1)-1).toNat=i by omega,show u=d by omega]
    | succ r ih =>
      rw [←Nat.add_assoc]
      exact recover (g r (by omega)) (y:=rewind c (r+1) u z) (ih (u+1) (by omega))
  intro i hi
  have a := trace d 0 rfl (j-i-1).toNat
  rw [frame,show j-↑d-↑t-↑(j-i-1).toNat-1+↑(t+d)=i by omega,rewind] at a
  dsimp only [z] at a
  rwa [show j-↑(j-i-1).toNat-1=i by omega] at a

end Rule30.HiddenTile.Restart
