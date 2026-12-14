import Rule30.MiniFirst

/-!
After a change, sites to its right in the moving frame are untouched.
Agreement of the old orbits at the next two sites therefore suffices
to carry the result of the long finite calculation to every occurrence.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)
open Packet Plan.Packed

theorem untouched (r : Row) (t : Nat) (i : Int) (hi : -25696<i) :
    right (restore r) t i = right r (9+t) i := by
  rw [Ground.add]
  apply Spatial.cone
  intro j _
  rw [restore,Forward.put,if_neg (by omega)]

theorem same_flip {r q : Row}
    (h : ∀ t≤17939, ∀ i≤ -25694, right r t i = right q t i)
    (t : Nat) (ht : t≤17939) (i : Int) (hi : i≤ -25694) :
    right (Forward.put r (-25696) true) t i =
      right (Forward.put q (-25696) true) t i := by
  induction t generalizing i with
  | zero =>
    have a : r i=q i := by simpa [Ground.right,run] using h 0 (by decide) i hi
    change Forward.put r (-25696) true (i+↑(0:Nat)) =
      Forward.put q (-25696) true (i+↑(0:Nat))
    rw [Int.natCast_zero,Int.add_zero,Forward.put,Forward.put,a]
  | succ t ih =>
    by_cases far : -25696<i
    · have same (x : Row) : right (Forward.put x (-25696) true) (t+1) i = right x (t+1) i := by
        apply Spatial.cone
        intro l _
        rw [Forward.put,if_neg (by omega)]
      rw [same,same];exact h _ ht _ hi
    rw [Ground.step,Ground.step,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
      ih (by omega) _ (by omega)]

theorem transported (r : Row) (h : Stable r) (t : Nat) (ht : t≤17939)
    (i : Int) (hi : i≤ -25694) :
    right (restore r) t i = right (restore base) t i := by
  apply same_flip _ t ht i hi
  intro s hs j hj
  rw [← Ground.add,← Ground.add]
  exact common r h _ (by omega) _ hj

theorem twice (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a) (k : Nat) :
    eval xs x (a+2*k) = eval xs x a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show a+2*(k+1)=a+2*k+1+1 by omega,flips _ _ _ (by omega),
      flips _ _ _ (by omega),ih,Bool.not_not]

theorem phase (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a) :
    eval xs x (a+641) = !eval xs x a := by
  rw [show a+641=a+2*320+1 by omega,flips _ _ _ (by omega),twice xs x a le 320]

def rim (x : Bool) := join 1 52 (segment >>> 25681) (if x then 17 else 19)
def packet (x : Bool) := join 1 41 resultBits (rim x)

theorem border (q : Row) (v : Bool) (h : Ground.EqualTo q base (-4))
    (g : q (-3)=true ∧ q (-2)=(!v) ∧ guard q (-2)) : Has q (-55) 57 (rim v) := by
  have s : Has q (-55) 52 (segment >>> 25681) := by
    intro i hi
    rw [Nat.testBit_shiftRight,block _ (by omega),
      show (-25736:Int)+↑(25681+i:Nat)= -55+i by omega]
    exact (h _ (by omega)).symm
  have b : Has q (-55+↑(52:Nat)) 5 (if v then 17 else 19) := by
    rcases g with ⟨g₁,g₂,g₃,g₄,g₅⟩
    intro i hi
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases e with e|e|e|e|e
    · subst i;rw [show (-55:Int)+↑(52:Nat)+↑(0:Nat)= -3 by decide,g₁]
      cases v <;> decide
    · subst i;rw [show (-55:Int)+↑(52:Nat)+↑(1:Nat)= -2 by decide,g₂]
      cases v <;> decide
    · subst i;rw [show (-55:Int)+↑(52:Nat)+↑(2:Nat)= -2+1 by decide,g₃]
      cases v <;> decide
    · subst i;rw [show (-55:Int)+↑(52:Nat)+↑(3:Nat)= -2+2 by decide,g₄]
      cases v <;> decide
    · subst i;rw [show (-55:Int)+↑(52:Nat)+↑(4:Nat)= -2+3 by decide,g₅]
      cases v <;> decide
  exact s.append b

theorem region (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a) :
    Has (right (restore (front (row xs x) a)) 17939) (-25736) 98 (packet (eval xs x a)) := by
  let r := front (row xs x) a
  have h : Has (right (restore r) 17939) (-25736) 41 resultBits := by
    intro i hi
    rw [transported r (stable _ _ _ le) _ (by decide) _ (by omega)]
    exact long i hi
  have b₁ := at_front xs x (a+641)
  dsimp only at b₁
  rw [phase _ _ _ le] at b₁
  have g := border _ _ (standard xs x (a+641) (by omega)) b₁
  rw [← nest] at g
  have b : Has (right (restore r) 17939) (-25736+↑(41:Nat)) 57 (rim (eval xs x a)) := by
    intro i hi
    rw [untouched _ _ _ (by omega),g _ hi,front]
    change right r (28*641) (-55+i-40*↑(641:Nat)) = _
    rw [show (-55:Int)+i-40*↑(641:Nat)= -25736+↑(41:Nat)+i by omega]
  exact h.append b

end Rule30.Diagonal.Packets.Mini.Contact
