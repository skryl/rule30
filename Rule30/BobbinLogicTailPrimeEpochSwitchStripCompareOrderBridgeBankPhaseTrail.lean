import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseSchedule

/-! Backtrace a difference from a later physical cell to the one
initial pin. Every edge has different predecessor values on the two
actual rows and is sensitive in at least one actual local context.
The single-bit change in 'effective' only tests a Boolean rule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (ray)

def openAt (x : Row) (i j : Int) :=
  i=j-2 ∨ (i=j-1 ∧ x j=false) ∨ (i=j ∧ x (j-1)=false)

def alter (x : Row) (i : Int) : Row := fun k => if k=i then !x k else x k

def applyAt (x : Row) (j : Int) := localRule (x (j-2)) (x (j-1)) (x j)

theorem effective {x : Row} {i j : Int} (g : openAt x i j) :
    applyAt (alter x i) j=(!applyAt x j) := by
  rcases g with e|⟨e,a⟩|⟨e,a⟩
  · subst i
    simp only [applyAt,alter,if_pos rfl,if_neg (by omega : j-1≠j-2),
      if_neg (by omega : j≠j-2)]
    exact (show ∀u v w : Bool,localRule (!u) v w=(!localRule u v w) by decide) _ _ _
  · subst i
    simp only [applyAt,alter,if_pos rfl,if_neg (by omega : j-2≠j-1),
      if_neg (by omega : j≠j-1),a]
    exact (show ∀u v : Bool,localRule u (!v) false=(!localRule u v false) by decide) _ _
  subst i
  simp only [applyAt,alter,if_pos rfl,if_neg (by omega : j-2≠j),
    if_neg (by omega : j-1≠j),a]
  exact (show ∀u v : Bool,localRule u false (!v)=(!localRule u false v) by decide) _ _

inductive Trail (x y : Row) (i : Int) : Nat → Int → Prop where
  | pin : x i≠y i → Trail x y i 0 i
  | link {u : Nat} {k j : Int} :
      Trail x y i u k → (openAt (ray x u) k j ∨ openAt (ray y u) k j) →
      ray x (u+1) j≠ray y (u+1) j → Trail x y i (u+1) j

private theorem back {x y : Row} {u : Nat} {j : Int}
    (v : ray x (u+1) j≠ray y (u+1) j) :
    ∃k : Int,ray x u k≠ray y u k ∧ (openAt (ray x u) k j ∨ openAt (ray y u) k j) := by
  rw [Carrier.advance,Carrier.advance] at v
  by_cases f : ray x u (j-2)=ray y u (j-2)
  · rw [f] at v
    have g := (show ∀a b c d e : Bool,localRule a b c≠localRule a d e →
      (b≠d ∧ (c=false ∨ e=false)) ∨ (c≠e ∧ (b=false ∨ d=false)) by decide) _ _ _ _ _ v
    rcases g with ⟨z,e|e⟩|⟨z,e|e⟩
    · exact ⟨j-1,z,Or.inl (Or.inr (Or.inl ⟨rfl,e⟩))⟩
    · exact ⟨j-1,z,Or.inr (Or.inr (Or.inl ⟨rfl,e⟩))⟩
    · exact ⟨j,z,Or.inl (Or.inr (Or.inr ⟨rfl,e⟩))⟩
    exact ⟨j,z,Or.inr (Or.inr (Or.inr ⟨rfl,e⟩))⟩
  exact ⟨j-2,f,Or.inl (Or.inl rfl)⟩

theorem trace {x y : Row} {i j : Int} (b : ∀k : Int,k≠i → x k=y k) {u : Nat}
    (g : ray x u j≠ray y u j) : Trail x y i u j := by
  induction u generalizing j with
  | zero =>
    simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero] at g
    by_cases z : j=i
    · subst j;exact .pin g
    exact False.elim (g (b _ z))
  | succ u ih =>
    obtain ⟨k,d,f⟩ := back g
    exact .link (ih d) f g

theorem path {j u : Nat} {r sign : Bool} (g : Hit j u r sign) :
    Trail (input false) (input true) 30 u (↑j-2) ∧
      Trail (input false) (input true) 30 (u+1) j := by
  have f : source (input false) u j≠source (input true) u j := by
    rw [(g false).2.2.1,(g true).2.2.1]
    cases sign <;> decide
  have t := trace (i:=30) (x:=input false) (y:=input true)
    (u:=u) (j:=(↑j:Int)-2) (fun k z => (other true k z).symm) f
  refine ⟨t,.link t (Or.inl (Or.inl rfl)) ?_⟩
  change Trio.bit (input false) j (u+1)≠Trio.bit (input true) j (u+1)
  rw [(g false).2.2.2,(g true).2.2.2]
  cases r <;> cases sign <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
