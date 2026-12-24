import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseRanks
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseRise

/-! Search one target half-period on the fixed zero input only.
At the selected tick both physical inputs have the same target
value. The incoming signals and the written values are opposite. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (ray sample)
open Trio (bit)
open Rail (Pair)

def probe (j t : Nat) :=
  let f := fun u => sample (input false) u j ^^ sample (input false) (u+4) j
  (!f t) && f (t+1)

def search (j t : Nat) : Nat → Nat
  | 0 => t
  | k+1 => if probe j t then t else search j (t+1) k

def matched (j t : Nat) := rising (input false) j 4 t

theorem probe_eq (j t : Nat) : probe j t=true ↔ matched j t := by
  simp [matched,probe,rising,gap,bit,Carrier.sample_eq]

variable {j u k h s : Nat}

theorem finds (e : ∃v : Nat,u≤v ∧ v<u+k ∧ matched j v) :
    let t := search j u k
    u≤t ∧ t<u+k ∧ matched j t := by
  induction k generalizing u with
  | zero => obtain ⟨v,b,l,_⟩ := e;omega
  | succ k ih =>
    dsimp only
    rw [search]
    split
    · exact ⟨Nat.le_refl _,by omega,(probe_eq _ _).mp (by assumption)⟩
    rename_i z
    obtain ⟨v,b,l,w⟩ := e
    have a : u≠v := by rintro rfl;exact z ((probe_eq _ _).mpr w)
    obtain ⟨lo,hi,g⟩ := ih (u:=u+1) ⟨v,by omega,by omega,w⟩
    exact ⟨by omega,by omega,g⟩

def Hit (j u : Nat) (r sign : Bool) :=
  ∀q : Bool,
    bit (input q) j u=r ∧ ray (input q) u (↑j-1)=false ∧
    source (input q) u j=(q ^^ sign) ∧ bit (input q) j (u+1)=(r ^^ (q ^^ sign))

theorem hit (a : Pair (input false) s 30 j 4 h) (l : s≤u) (m : matched j u) :
    Hit j u (bit (input false) j u) (source (input false) u j) := by
  have c := m.2
  have z := m.1
  rw [changes a l,z,Bool.false_xor] at c
  rw [gap,bit,bit,shift] at z
  rw [source,source,shift] at c
  intro q
  cases q with
  | false =>
    rw [Bool.false_xor]
    exact ⟨rfl,(a.right _ l).zero,rfl,(a.right _ l).write⟩
  | true =>
    have b := a.right (u+4) (by omega)
    have g := b.zero
    have w := b.write
    rw [shift] at g
    rw [show u+4+1=u+1+4 by omega,source,shift,shift] at w
    have e := (show ∀r s : Bool,(r ^^ s)=false → s=r by decide) _ _ z
    have f := (show ∀r s : Bool,(r ^^ s)=true → s=(true ^^ r) by decide) _ _ c
    rw [e,f] at w
    exact ⟨e,g,f,w⟩

theorem next (a : ∀q : Bool,Pair (input q) s 30 j 4 h) (l : s≤u)
    {r sign : Bool} (b : Hit j u r sign) : Hit j (u+h) (!r) sign := by
  intro q
  have v := (a q).right u l
  have w := (a q).right (u+h) (by omega)
  have c : bit (input q) j (u+h)=(!r) :=
    v.flip.trans (congrArg Bool.not (b q).1)
  have f : source (input q) (u+h) j=(q ^^ sign) :=
    (v.lower _ (by omega)).trans (b q).2.2.1
  refine ⟨c,w.zero,f,?_⟩
  rw [bit] at c ⊢
  rw [w.write,c,f]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
