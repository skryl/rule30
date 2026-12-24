import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleActions

/-! Any three clear/invert decisions can be compiled into the three
pins. At each stage all four cases of decision and current memory
occur. The initial latch value is determined by the program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple

def compile (a b c : Bool) :=
  let q := a ^^ b
  let r := a ^^ c
  (q,r,a ^^ farBit q r)

def commands (q r s : Bool) := (mode q r s 0,mode q r s 1,mode q r s 2)

theorem right : ∀a b c : Bool,
    let (q,r,s) := compile a b c
    commands q r s=(a,b,c) := by decide +kernel

theorem left : ∀q r s : Bool,
    let (a,b,c) := commands q r s
    compile a b c=(q,r,s) := by decide +kernel

def step (q r s : Bool) (k v : Nat) (m : Bool) :=
  get q r s 400 (visit k+(v+1))=m ∧
  get q r s 403 (visit k+2+(v+1))=applyMode m (get q r s 403 (visit k+2+v))

theorem issued (q r s : Bool) (k v : Nat) (l : v<3) :
    step q r s k v (mode q r s v) := by
  refine ⟨command _ _ _ _ _ l,?_⟩
  rw [execution _ _ _ _ _ l,execution _ _ _ _ _ (by omega),latch]

theorem programmed (a b c : Bool) (k : Nat) :
    let (q,r,s) := compile a b c
    step q r s k 0 a ∧ step q r s k 1 b ∧ step q r s k 2 c := by
  have h (q r s : Bool) (e : commands q r s=(a,b,c)) :
      step q r s k 0 a ∧ step q r s k 1 b ∧ step q r s k 2 c := by
    simp only [commands,Prod.mk.injEq] at e
    rw [←e.1,←e.2.1,←e.2.2]
    exact ⟨issued q r s k 0 (by decide),issued q r s k 1 (by decide),
      issued q r s k 2 (by decide)⟩
  exact h _ _ _ (right a b c)

private theorem combinations : ∀v : Fin 3,∀m z : Bool,∃q r s : Bool,
    mode q r s v.val=m ∧ latch q r s v.val=z := by decide +kernel

theorem all (v : Nat) (l : v<3) (m z : Bool) :
    ∃q r s : Bool,∀k : Nat,
      step q r s k v m ∧ get q r s 403 (visit k+2+v)=z := by
  obtain ⟨q,r,s,a,b⟩ := combinations ⟨v,l⟩ m z
  refine ⟨q,r,s,fun k => ⟨?_,(execution q r s k v (by omega)).trans b⟩⟩
  have f := issued q r s k v l
  rwa [a] at f

theorem outputs (q r s : Bool) (k : Nat) :
    get q r s 403 (visit k+3)=(r && (q == s)) ∧
    get q r s 403 (visit k+5)=(s && (q ^^ r)) := by
  rw [show visit k+3=visit k+2+1 by omega,show visit k+5=visit k+2+3 by omega,
    execution _ _ _ _ _ (by decide),execution _ _ _ _ _ (by decide)]
  cases q <;> cases r <;> cases s <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
