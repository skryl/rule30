import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsCount

/-! Compute the parity of a transition over the lower words.
The block transition has odd parity at every rank. Some actual
single tick within each block also has odd parity. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Rule30.WriteChain.Bank.Degree (Word Table parity linear)
open Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)

def table (x : Row) (p s n : Nat) (f : Nat → Bool) :=
  parity n (fun w => f (mark x p s w n))

def action (x : Row) (p s n d : Nat) (w : Word) :=
  let t := mark x p s w n
  get x p t n ^^ get x p (t+d) n

def observed (x : Row) (p n t : Nat) := get x p t n

theorem next (x : Row) (p s n : Nat) (w : Word) (b : Bool) :
    let t := mark x p s w n
    mark x p s (slot w n b) (n+1)=if get x p t n=b then t else t+width p n := by
  have a : mark x p s (slot w n b) n=mark x p s w n :=
    same _ _ _ (fun i l => if_pos l)
  rw [advance,a,slot,if_neg (Nat.lt_irrefl n)]

theorem halves (x : Row) (p s n : Nat) (f : Nat → Bool) :
    table x p s (n+1) f=(table x p s n f ^^ table x p s n (fun t => f (t+width p n))) := by
  rw [table,table,table,parity,←linear]
  congr 1
  funext w
  rw [next,next]
  cases get x p (mark x p s w n) n <;> simp [Bool.xor_comm]

theorem shifted (x : Row) (p n s u : Nat) (f : Nat → Bool) :
    table x p (s+u) n f=table x p s n (fun t => f (t+u)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [halves,halves,ih,ih]
    simp only [show ∀t : Nat,t+u+width p n=t+width p n+u from fun _ => by omega]

theorem sweep (x : Row) (p s n : Nat) (f : Nat → Bool) :
    (table x p s n f ^^ table x p (s+p) n f)=(f s ^^ f (s+width p n)) := by
  induction n generalizing f with
  | zero => simp [width,table,parity,mark]
  | succ n ih =>
    rw [halves,halves,show ∀a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))
      by decide,ih,ih,double,←Nat.add_assoc]
    exact (show ∀a b c : Bool,((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem measured (x : Row) (p s n d : Nat) :
    parity n (action x p s n d)=(table x p s n (observed x p n) ^^
      table x p (s+d) n (observed x p n)) := by
  rw [shifted,table,table,←linear]
  rfl

variable {x : Row} {p s n : Nat}

theorem odd (h : Base x p) (g : age x p n≤s) : parity n (action x p s n p)=true := by
  rw [measured,sweep,observed,observed,doubled h n g]
  exact (show ∀b : Bool,(b ^^ !b)=true by decide) _

theorem step (h : Base x p) (g : age x p n≤s) :
    ∃u : Nat,u<p ∧ parity n (action x p (s+u) n 1)=true := by
  apply Classical.byContradiction
  intro bad
  have sameTime (k : Nat) (l : k≤p) :
      table x p s n (observed x p n)=table x p (s+k) n (observed x p n) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      apply Eq.trans (ih (by omega))
      apply (show ∀a b : Bool,(a ^^ b)≠true → a=b by decide)
      rw [←Nat.add_assoc,←measured]
      exact fun e => bad ⟨k,l,e⟩
  have v := odd h g
  rw [measured,←sameTime p (Nat.le_refl p),Bool.xor_self] at v
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
