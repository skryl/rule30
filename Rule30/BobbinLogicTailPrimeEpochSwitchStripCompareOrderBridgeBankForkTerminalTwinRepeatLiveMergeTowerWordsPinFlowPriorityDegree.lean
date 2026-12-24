import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityMemory

/-! Every sufficiently late truth table has odd parity.
All n command bits and the old register are independent,
literal initial cells. No changes occur between observations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word Table parity essential each)

def flags (n : Nat) (w : Word) : Tape := fun i =>
  if i<n ∧ w i=true then some false else none

def initial (n : Nat) (w : Word) := row (w n) (flags n w)

def output (n t : Nat) : Table := fun w => ray (initial n w) t 8

theorem pins (n : Nat) (w : Word) :
    initial n w 8=w n ∧ ∀i : Nat,i<n → initial n w (upper i)=w i := by
  refine ⟨old (w n) (flags n w) (fun _ => false),?_⟩
  intro i l
  rw [initial,row,(raw _ _ _ i).1,flags]
  cases f : w i <;> simp [l,f]

theorem other (n : Nat) (w : Word) (j : Int) (e : j≠8)
    (l : ∀i : Nat,i<n → j≠upper i) : initial n w j=initial n (fun _ => false) j := by
  rw [initial,initial,row,row,prepare,prepare]
  split
  next v =>
    let s := (-1-j).toNat
    have g : s/8<n → s%8≠0 := by
      intro f d
      apply l (s/8) f
      unfold s at d f ⊢
      unfold upper
      omega
    change field (flags n w) s=field (flags n (fun _ => false)) s
    by_cases u : s/8<n ∧ w (s/8)=true
    · simp [field,flags,u,g u.1]
    simp [field,flags,u]
  unfold idle
  split
  · cases w n
    · rfl
    exact (Fanout.other _ e).symm
  rfl

theorem bounded (n : Nat) (w : Word) (j : Int) (e : j< -8*↑n ∨ 9<j) :
    initial n w j=false :=
  fixed _ _ _ n (fun i l => by rw [flags,if_neg (by omega)]) e

theorem different (n t : Nat) (l : 4*n+1≤t) (w : Word) :
    (ray (row false (flags n w)) t 8 ^^ ray (row true (flags n w)) t 8)=true ↔
      ∀i : Nat,i<n → w i=false := by
  by_cases g : ∀i : Nat,flags n w i=none
  · have f (i : Nat) (e : i<n) : w i=false := by
      have a := g i
      cases h : w i <;> simp [flags,h,e] at a ⊢
    exact ⟨fun _ => f,fun _ => (show ∀a b : Bool,a≠b → (a ^^ b)=true by decide)
      _ _ (survives (fun _ => false) g t)⟩
  have z : ∃i c,First (flags n w) i c := by
    apply Classical.byContradiction
    intro a
    apply g
    intro i
    cases h : flags n w i with
    | none => rfl
    | some c => exact False.elim (a (find h))
  obtain ⟨i,c,h⟩ := z
  have a : i<n ∧ w i=true := by
    have e := h.1
    unfold flags at e
    split at e
    · assumption
    contradiction
  have b := erased (fun _ => false) h (t:=t) (by omega) 8 (Int.le_refl _)
  constructor
  · intro e
    rw [row,row,b,Bool.xor_self] at e
    contradiction
  intro f
  have z := f i a.1
  rw [a.2] at z
  contradiction

theorem zeroParity (n : Nat) (f : Table)
    (g : ∀w : Word,f w=true ↔ ∀i : Nat,i<n → w i=false) : parity n f=true := by
  induction n generalizing f with
  | zero =>
    rw [parity]
    exact (g _).mpr (fun _ h => False.elim (by omega))
  | succ n ih =>
    rw [parity]
    apply ih
    intro w
    have e : f (Relay.slot w n true)=false := by
      cases h : f (Relay.slot w n true)
      · rfl
      have b := (g _).mp h n (Nat.lt_succ_self n)
      simp [Relay.slot] at b
    rw [e,Bool.xor_false,g]
    constructor
    · intro b i l
      simpa [Relay.slot,l] using b i (by omega)
    intro b i l
    rw [Relay.slot]
    split
    · exact b i (by assumption)
    rfl

theorem degree (n t : Nat) (l : 4*n+1≤t) : parity (n+1) (output n t)=true := by
  have f (w : Word) (b : Bool) : initial n (Relay.slot w n b)=row b (flags n w) := by
    have g : flags n (Relay.slot w n b)=flags n w := by
      funext i
      by_cases e : i<n <;> simp [flags,Relay.slot,e]
    rw [initial,g]
    simp [Relay.slot]
  rw [parity]
  apply zeroParity
  intro w
  rw [output,output,f,f]
  exact different n t l w

theorem usesAll (n t i : Nat) (g : 4*n+1≤t) (l : i≤n) : essential (n+1) i (output n t) :=
  each _ _ (degree n t g) i (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
