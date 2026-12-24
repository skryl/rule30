import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcStore

/-! Compute the launch date using just the zero row. The preceding
write on ray 118 lies at most four ticks before that launch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray sample)
open Rail (Pair)
open Trio (bit)

def probe (j d u : Nat) :=
  let f := fun t => sample (input false) t 118
  let g := fun t => sample (input false) (t+d) (↑j-2)
  (f u ^^ f (u+4)) && (g u ^^ g (u+4))

def search (j d u : Nat) : Nat → Nat
  | 0 => u
  | m+1 => if probe j d u then u else search j d (u+1) m

def ready (n t : Nat) := max (thresholdAt n) t+47

def pick (n t d : Nat) := search (position n) d (ready n t) (span n)

variable {n j d u k : Nat}

theorem reads (j d u : Nat) : probe j d u=true ↔ signal (input false) 118 j 4 d u := by
  simp only [probe,Carrier.sample_eq,signal,gap,bit,source,Bool.and_eq_true,
    show u+4+d=u+d+4 by omega]
  exact and_congr_right fun _ =>
    (show ∀a b : Bool,(a ^^ b)=true ↔ a≠b by decide) _ _

private theorem finds (e : ∃v : Nat,u≤v ∧ v<u+k ∧ signal (input false) 118 j 4 d v) :
    let t := search j d u k
    u≤t ∧ t<u+k ∧ signal (input false) 118 j 4 d t := by
  induction k generalizing u with
  | zero => obtain ⟨v,l,r,_⟩ := e;omega
  | succ k ih =>
    dsimp only
    rw [search]
    split
    · exact ⟨Nat.le_refl _,by omega,(reads _ _ _).mp (by assumption)⟩
    rename_i a
    obtain ⟨v,l,r,z⟩ := e
    have f : u≠v := by rintro rfl;exact a ((reads _ _ _).mpr z)
    obtain ⟨y,m,b⟩ := ih (u:=u+1) ⟨v,by omega,by omega,z⟩
    exact ⟨by omega,by omega,b⟩

theorem mid (q : Bool) (l : 1<n) :
    Pair (input q) (thresholdAt n) 118 (position n) (4+4) (span n) := by
  have f := pair q l
  rw [second,show span 1=4+4 by rfl] at f
  exact f

theorem low (q : Bool) (l : 1<n) :
    Pair (input q) (thresholdAt n) 30 118 4 (4+4) := by
  have a := paired q (show 0<n by omega)
  have b := mid q l
  exact ⟨by decide,by decide,by decide,by decide,a.left,b.left⟩

theorem selected (l : 1<n) (t d : Nat) :
    let u := pick n t d
    ready n t≤u ∧ u<ready n t+span n ∧ signal (input false) 118 (position n) 4 d u := by
  have f : thresholdAt n≤ready n t := by unfold ready;omega
  exact finds (existsSignal (mid false l) f d)

theorem retained (l : 1<n) (t d : Nat) :
    ∃b : Nat,max (thresholdAt n) t+43≤b ∧ Held (input false) 118 4 b (pick n t d) := by
  obtain ⟨a,_,f⟩ := selected l t d
  unfold ready at a
  obtain ⟨b,z,c⟩ := store (mid false l) (by omega) f
  have h := c.recent
  exact ⟨b,by omega,c⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
