import Rule30.CyclicScanBobbinCircuitVerdict

/-! Shannon expansion compiles any Boolean truth table. A list of such functions can also provide the complete bit string for arbitrary further execution of Bobbin. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

namespace Formula

variable {ι κ : Type}

def neg (a : Formula ι) := node .neither a a
def disjunction (a b : Formula ι) := (node .neither a b).neg
def branch (s a b : Formula ι) := (node .both s a).disjunction (node .both s.neg b)

theorem negate (σ : ι → Bool) (a : Formula ι) : a.neg.value σ=(!a.value σ) := by
  simp [neg,value,Gate.result]

theorem disjoin (σ : ι → Bool) (a b : Formula ι) :
    (a.disjunction b).value σ=(a.value σ || b.value σ) := by
  rw [disjunction,negate,value,Gate.result]
  cases a.value σ <;> cases b.value σ <;> rfl

theorem chooseBranch (σ : ι → Bool) (s a b : Formula ι) :
    (s.branch a b).value σ=if s.value σ then a.value σ else b.value σ := by
  rw [branch,disjoin,value,value,negate,Gate.result,Gate.result]
  cases s.value σ <;> simp

def plug (f : ι → Formula κ) : Formula ι → Formula κ
  | .input (.bit b) => .input (.bit b)
  | .input (.site i) => f i
  | .node g a b => .node g (a.plug f) (b.plug f)

theorem substituted (σ : κ → Bool) (f : ι → Formula κ) (g : Formula ι) :
    (g.plug f).value σ=g.value (fun i => (f i).value σ) := by
  induction g with
  | input p => cases p <;> rfl
  | node g a b ia ib => rw [plug,value,ia,ib,value]

def synth : (n : Nat) → ((Fin n → Bool) → Bool) → Formula (Fin n)
  | 0,f => .input (.bit (f Fin.elim0))
  | n+1,f =>
    let pick := fun b => (synth n (fun τ => f (Fin.cases b τ))).plug
      (fun i => input (.site i.succ))
    branch (input (.site 0)) (pick true) (pick false)

theorem realizes (n : Nat) (f : (Fin n → Bool) → Bool) (σ : Fin n → Bool) :
    (synth n f).value σ=f σ := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → Bool)=σ := by funext i; exact Fin.elim0 i
    exact congrArg f e
  | succ n ih =>
    have e : Fin.cases (motive:=fun _ => Bool) (σ 0) (fun i => σ i.succ)=σ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [synth]
    dsimp only
    rw [chooseBranch,substituted,substituted,ih,ih]
    simp only [value,Input.read]
    cases h : σ 0 <;> rw [h] at e <;> simpa using congrArg f e

end Formula

theorem truthTable (n : Nat) (f : (Fin n → Bool) → Bool) :
    ∃x : Board (Fin n),∀σ, (tape σ x).length=5*x.length ∧
      ((∃t,line source (tape σ x) t=[]) ↔ f σ=true) := by
  refine ⟨(Formula.synth n f).test,fun σ => ⟨size σ _,?_⟩⟩
  rw [Formula.decides,Formula.realizes]

def translate (n : Nat) (fs : List ((Fin n → Bool) → Bool)) :=
  fs.map (Formula.synth n)

theorem translated (n : Nat) (fs : List ((Fin n → Bool) → Bool)) (σ : Fin n → Bool) :
    evaluate σ (translate n fs)=fs.map (fun f => f σ) := by
  simp [evaluate,translate,List.map_map,Function.comp_def,Formula.realizes]

theorem execute (n : Nat) (fs : List ((Fin n → Bool) → Bool)) (σ : Fin n → Bool) (k : Nat) :
    let gs := translate n fs
    line source (seed σ gs) (nextDate σ gs+k)=line source (fs.map (fun f => f σ)) (fs.length+k) := by
  dsimp only
  rw [continued,translated,translate,List.length_map]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
