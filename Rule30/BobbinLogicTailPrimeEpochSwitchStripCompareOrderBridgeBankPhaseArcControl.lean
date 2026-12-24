import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcFirst

/-! The two cells immediately west of a permanently low guard
agree. A maximum-speed path from 118 reaches one of them for
either parity of the target. Only the eastern member of this pair
is a direct input to the target update. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair Contact travel)
open Trio (bit)

def length (n : Nat) := (position n-120)/2

def normal (i j d : Nat) := j=i+2*d+2 ∨ j=i+2*d+3

variable {x : Row} {n i j s p h u d : Nat}

theorem spare (a : Pair x s i j p h) : i+2≤j := by
  have g := a.order
  by_cases e : j=i+1
  · have f := (a.right s (Nat.le_refl _)).zero
    have z := (a.right (s+p) (by omega)).zero
    rw [e,Int.natCast_succ,Int.add_sub_cancel] at f z
    rw [(a.left s (Nat.le_refl _)).flip,f] at z
    contradiction
  omega

theorem geometry (l : 1<n) : normal 118 (position n) (length n) := by
  have g := spare (mid false l)
  unfold normal length
  omega

theorem twin (a : Pair x s i j p h) (l : s≤u) :
    ray x u (↑j-3)=source x u j := by
  have v := (a.right (u+1) (by omega)).zero
  rw [Carrier.advance,(a.right u l).zero,show (↑j:Int)-1-2=↑j-3 by omega,
    show (↑j:Int)-1-1=↑j-2 by omega,localRule,Bool.or_false] at v
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ v

theorem endpoint (a : Pair x s i j p h) (l : s≤u) (g : normal i j d) :
    ray x (u+d) (travel i d)=source x (u+d) j := by
  rcases g with g|g
  · rw [show travel i d=(↑j:Int)-2 by unfold travel;omega]
    rfl
  rw [show travel i d=(↑j:Int)-3 by unfold travel;omega]
  exact twin a (by omega)

def sender (u : Nat) := bit (input false) 118 u

def control (j u d : Nat) := source (input false) (u+d) j

def sign (j u d : Nat) := sender u ^^ control j u d

theorem live (a : signal (input false) 118 j 4 d u) (q : Bool) :
    bit (input q) 118 u=(q ^^ sender u) ∧
    source (input q) (u+d) j=(q ^^ control j u d) := by
  obtain ⟨g,f⟩ := a
  rw [gap,bit,bit,shift] at g
  rw [source,source,shift] at f
  cases q with
  | false => rw [Bool.false_xor,Bool.false_xor];exact ⟨rfl,rfl⟩
  | true =>
    exact ⟨(show ∀a b : Bool,(a ^^ b)=true → b=(true ^^ a) by decide) _ _ g,
      (show ∀a b : Bool,a≠b → b=(true ^^ a) by decide) _ _ f⟩

theorem wire (a : signal (input false) 118 j 4 d u) (q : Bool) :
    source (input q) (u+d) j=(bit (input q) 118 u ^^ sign j u d) := by
  rw [(live a q).1,(live a q).2,sign,←Bool.xor_assoc,Bool.xor_assoc q,
    Bool.xor_self,Bool.xor_false]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
