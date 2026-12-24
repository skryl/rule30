import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcFour

/-! Across both phase bits the same physical sender and destination
realize a recurring two-input controlled action. The flight mask is
common precisely along the sensitive edges of its truth table. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair Contact travel)
open Trio (bit test)

structure Action (x : Row) (i j u d h : Nat) (b w : Bool) : Prop where
  sender : bit x i u=b
  pulse : source x (u+d) j=w
  arrived : ray x (u+d) (travel i d)=w
  guard : ray x (u+d) (↑j-1)=false
  write : bit x j (u+d+1)=(bit x j (u+d) ^^ w)
  next : bit x j (u+d+h)=(!bit x j (u+d))
  mask : Rail.mask (ray x u) i d=(b ^^ w)
  even : j=i+2*d+2 → Contact x i j u d b (bit x j (u+d)) (b ^^ w)

variable {x : Row} {i j p d u s h : Nat} {b w : Bool}

theorem actionAt (g : Pair x s i j p h) (l : s≤u) (z : normal i j d)
    (a : bit x i u=b) (f : source x (u+d) j=w) : Action x i j u d h b w := by
  have v := g.right (u+d) (by omega)
  have y := (endpoint g l z).trans f
  refine ⟨a,f,y,v.zero,?_,v.flip,?_,?_⟩
  · rw [bit,bit,v.write,f]
  · rw [Carrier.add,Rail.path] at y
    rw [bit] at a
    rw [a] at y
    exact (show ∀b m w : Bool,(b ^^ m)=w → m=(b ^^ w) by decide) _ _ _ y
  intro m
  apply Rail.realize g l m
  refine ⟨a,rfl,?_⟩
  rw [f,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem actionAgain (g : Pair x s i j p h) (l : s≤u) (z : normal i j d)
    (a : Action x i j u d h b w) (k : Nat) : Action x i j (u+h*k) d h b w := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using a
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    apply actionAt g (by omega) z
    · exact (Rail.leftAt g (show s≤u+h*k by omega) _ (Int.le_refl _)).trans ih.sender
    rw [show u+h*k+h+d=u+h*k+d+h by omega]
    exact ((g.right (u+h*k+d) (by omega)).lower _ (by omega)).trans ih.pulse

def Table (x : Row) (i j p h d u : Nat) (f g z m : Bool) :=
  ∀a b : Bool,∀k : Nat,Action (rows x p a b) i j (u+h*k) d h
    (m ^^ (a ^^ b)) (test f g z a b)

theorem circuit (g : Pair x s i j (p+p) h) (l : s≤u) (z : normal i j d)
    (e : cross x i j p d u) :
    ∃f r w : Bool,Table x i j p h d u f r w (bit x i u) := by
  obtain ⟨f,r,w,v⟩ := truth e
  refine ⟨f,r,w,?_⟩
  intro a b k
  have y := shiftedPair g a b
  exact actionAgain y l z (actionAt y l z (launchBit g l e a b) (v a b)) k

def traceMask (x : Row) (i p u d : Nat) (a b : Bool) :=
  Rail.mask (ray (rows x p a b) u) i d

theorem sensitive {f r w m : Bool} (g : Table x i j p h d u f r w m)
    (k : Nat) (a b : Bool) :
    let val := traceMask x i p (u+h*k) d
    (val false b=val true b ↔ b=r) ∧ (val a false=val a true ↔ a=f) := by
  dsimp only [traceMask]
  rw [(g false b k).mask,(g true b k).mask,(g a false k).mask,(g a true k).mask]
  exact (show ∀a b f r w m : Bool,
    ((m ^^ (false ^^ b) ^^ test f r w false b)=(m ^^ (true ^^ b) ^^ test f r w true b) ↔ b=r) ∧
    ((m ^^ (a ^^ false) ^^ test f r w a false)=(m ^^ (a ^^ true) ^^ test f r w a true) ↔ a=f)
    by decide) _ _ _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
