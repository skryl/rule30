import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSource

/-! A fixed downstream target for every input of a given rank.
Search the common prefix for the first permanently low neighbour
after the loaded bit. It exists no later than the next clock rank. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (Agree ray)

def waitAt (n : Nat) := ready seed (n+1)

def period (n : Nat) := span (n+1)

def low (n j : Nat) :=
  (List.range (period n)).all fun r => !Carrier.sample seed (waitAt n+r) j

def scan (n i : Nat) : Nat → Nat
  | 0 => i
  | m+1 => if low n i then i else scan n (i+1) m

def stop (n : Nat) := scan n (tap n) (tap (n+1)-1-tap n)

def gate (n : Nat) := stop n+1

theorem length (n : Nat) : 0<period n := lapse _

theorem check (n j : Nat) :
    low n j=true ↔ ∀r : Nat,r<period n → ray seed (waitAt n+r) j=false := by
  simp [low,List.all_eq_true,Carrier.sample_eq]

theorem again {n t : Nat} (l : waitAt n≤t) :
    Agree (↑(tap (n+1))-1) (ray seed (t+period n)) (ray seed t) :=
  (clock defect (n+1)).prior.later l

theorem alwaysLow {n j : Nat} (a : j<tap (n+1)) (h : low n j=true)
    (t : Nat) (l : waitAt n≤t) : ray seed t j=false := by
  have z := length n
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t<waitAt n+period n
    · have f := (check n j).mp h (t-waitAt n) (by omega)
      rwa [Nat.add_sub_of_le l] at f
    have c := again (n:=n) (t:=t-period n) (by omega) j (by omega)
    rw [Nat.sub_add_cancel (by omega)] at c
    exact c.trans (ih _ (by omega) (by omega))

theorem hit {n j : Nat} (a : j<tap (n+1)) (h : low n j≠true)
    (t : Nat) (l : waitAt n≤t) :
    ∃r : Nat,r<period n ∧ ray seed (t+r) j=true := by
  induction l with
  | refl =>
    apply Classical.byContradiction
    intro f
    apply h
    rw [check]
    intro r l
    exact (show ∀u : Bool,u≠true → u=false by decide) _
      (fun b => f ⟨r,l,b⟩)
  | step l ih =>
    rename_i t
    obtain ⟨r,b,f⟩ := ih
    cases r with
    | zero =>
      refine ⟨period n-1,by omega,?_⟩
      rw [show t+1+(period n-1)=t+period n by omega,again l _ (by omega)]
      exact f
    | succ r =>
      refine ⟨r,by omega,?_⟩
      rw [show t+1+r=t+(r+1) by omega]
      exact f

theorem search (n i m : Nat) (z : low n (i+m)=true) :
    i≤scan n i m ∧ scan n i m≤i+m ∧ low n (scan n i m)=true ∧
      ∀j : Nat,i≤j → j<scan n i m → low n j≠true := by
  induction m generalizing i with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,z,fun _ _ _ => by rw [scan] at *;omega⟩
  | succ m ih =>
    rw [scan]
    split
    · exact ⟨Nat.le_refl _,by omega,by assumption,fun _ _ _ => by omega⟩
    rename_i a
    obtain ⟨l,b,f,u⟩ := ih (i+1) (by rw [show i+1+m=i+(m+1) by omega];exact z)
    refine ⟨by omega,by omega,f,?_⟩
    intro j e v
    by_cases d : j=i
    · rwa [d]
    exact u _ (by omega) v

theorem found (n : Nat) :
    tap n≤stop n ∧ stop n<tap (n+1) ∧ low n (stop n)=true ∧
      ∀j : Nat,tap n≤j → j<stop n → low n j≠true := by
  have a : tap n<tap (n+1) := taller defect (Nat.lt_succ_self _)
  have z : low n (tap n+(tap (n+1)-1-tap n))=true := by
    rw [check]
    intro r l
    rw [show (↑(tap n+(tap (n+1)-1-tap n):Nat):Int)=↑(tap (n+1))-1 by omega]
    exact (clock defect (n+1)).guard (Nat.le_add_right _ _)
  obtain ⟨u,v,g,e⟩ := search n _ _ z
  unfold stop
  exact ⟨u,by omega,g,e⟩

theorem guard (n t : Nat) (b : waitAt n≤t) : ray seed t (stop n)=false :=
  alwaysLow (found n).2.1 (found n).2.2.1 t b

theorem later (n : Nat) : tap n<stop n := by
  have a := (found n).1
  by_cases l : tap n=stop n
  · have g := (clock defect n).flip (waitAt n) (settled defect (Nat.le_succ n))
    change ray seed _ (↑(tap n))=(!ray seed _ (↑(tap n))) at g
    rw [l,guard n _ (Nat.le_add_right _ _),guard n _ (Nat.le_refl _)] at g
    contradiction
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
