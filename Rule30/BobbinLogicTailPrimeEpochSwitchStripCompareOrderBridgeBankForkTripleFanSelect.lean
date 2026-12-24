import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRise

/-! A common, computable schedule. Read only a fixed reference
row to locate the observation times. The same schedule works
without intervention on all eight initial rows. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave

def check (n t : Nat) :=
  let y := fold (fun r => Carrier.sample base r (destination n))
  (!y t) && y (t+1)

def seek (n t : Nat) : Nat → Nat
  | 0 => t
  | m+1 => if check n t then t else seek n (t+1) m

theorem agrees (n t : Nat) : check n t=true ↔ rises n t := by
  unfold check rises
  have e : (fun r => Carrier.sample base r (destination n))=value n := by
    funext r
    exact Carrier.sample_eq _ _ _
  simp only [e,Bool.and_eq_true,Bool.not_eq_true',oldTable]

private theorem selected (n t m : Nat)
    (e : ∃u : Nat,t≤u ∧ u<t+m ∧ rises n u) :
    t≤seek n t m ∧ seek n t m<t+m ∧ rises n (seek n t m) := by
  induction m generalizing t with
  | zero => obtain ⟨u,l,b,_⟩ := e;omega
  | succ m ih =>
    rw [seek]
    split
    · exact ⟨Nat.le_refl _,by omega,(agrees _ _).mp (by assumption)⟩
    rename_i v
    obtain ⟨u,l,b,g⟩ := e
    have d : u≠t := by rintro rfl;exact v ((agrees _ _).mpr g)
    obtain ⟨h,j,y⟩ := ih (t+1) ⟨u,by omega,by omega,g⟩
    exact ⟨by omega,by omega,y⟩

def select (n t : Nat) := seek n (fromTime n t) (width (n+1))

theorem choice (n t : Nat) :
    let u := select n t
    fromTime n t≤u ∧ u<fromTime n t+width (n+1) ∧ rises n u :=
  selected _ _ _ (existsRise _ _ (Nat.le_max_left _ _))

def endAt : Nat → Nat
  | 0 => settled
  | n+1 => select n (endAt n)+1

def date (n : Nat) := select n (endAt n)

private theorem limits (n t u : Nat) (h : fromTime n u≤t) :
    fromTime n 0≤t ∧ u≤beginAt n t := by
  unfold fromTime at h
  unfold fromTime beginAt
  omega

theorem order (n : Nat) :
    let t := date n
    fromTime n 0≤t ∧ endAt n≤beginAt n t ∧ t<beginAt (n+1) (date (n+1)) ∧
      rises n t := by
  have h : fromTime n (endAt n)≤date n := (choice _ _).1
  have y : fromTime (n+1) (date n+1)≤date (n+1) := (choice (n+1) (endAt (n+1))).1
  have a := limits _ _ _ h
  exact ⟨a.1,a.2,(limits _ _ _ y).2,(choice n (endAt n)).2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
