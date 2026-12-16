import Rule30.TagRelayApexSynth
import Rule30.TagRelayApexTrioCompile

/-! Three symbols suffice and are necessary if each symbol returns
to the same sixteen canonical phases and has a fixed state map.
A binary alphabet has to sacrifice at least one permutation to
obtain any singular map. Its remaining units commute. -/
namespace Rule30.TagRelay.Apex.Minimal
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Synth (Table)

def injective (f : Table) := ∀ i j, f i=f j → i=j

def eval (g : Bool → Table) : List Bool → Table
  | [],i => i
  | c::cs,i => eval g cs (g c i)

private theorem closed (g : Bool → Table) (h : ∀ c, injective (g c))
    (cs : List Bool) : injective (eval g cs) := by
  induction cs with
  | nil => exact fun _ _ e => e
  | cons c cs ih => exact fun _ _ e => h c _ _ (ih _ _ e)

private theorem factor (g : Bool → Table) (c : Bool) (cs : List Bool)
    (h : injective (eval g (c::cs))) : injective (g c) ∧ injective (eval g cs) := by
  have a : injective (g c) := fun i j e => h _ _ (congrArg (eval g cs) e)
  refine ⟨a,?_⟩
  intro i j e
  obtain ⟨u,rfl⟩ := Synth.onto_of_injective _ a i
  obtain ⟨v,rfl⟩ := Synth.onto_of_injective _ a j
  exact congrArg _ (h u v e)

private theorem one_letter (g : Bool → Table) (b : Bool) (bad : ¬injective (g b))
    (cs : List Bool) (h : injective (eval g cs)) (i : Nibble) :
    eval g cs (g (!b) i)=g (!b) (eval g cs i) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p,q⟩ := factor _ _ _ h
    have e : c≠b := fun e => bad (e ▸ p)
    have a : c=(!b) := by cases b <;> cases c <;> first | rfl | contradiction
    subst c
    exact ih q _

theorem commute (g : Bool → Table) (b : Bool) (bad : ¬injective (g b))
    (p q : List Bool) (hp : injective (eval g p)) (hq : injective (eval g q)) (i : Nibble) :
    eval g p (eval g q i)=eval g q (eval g p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨a,t⟩ := factor _ _ _ hp
    have e : c≠b := fun e => bad (e ▸ a)
    have s : c=(!b) := by cases b <;> cases c <;> first | rfl | contradiction
    rw [eval,eval,s,←one_letter g b bad q hq,ih t]

private theorem swapped (a b : Nibble) : injective (Synth.swap a b) := by
  exact fun i j h => (action_injective (Synth.exchange a b) i j).mp
    (by rw [Synth.exchange_correct,Synth.exchange_correct,h])

theorem binary (g : Bool → Table) : ¬∀ f : Table, ∃ cs : List Bool, eval g cs=f := by
  intro h
  obtain ⟨z,hz⟩ := h (fun _ => 0)
  have bad : ∃ b, ¬injective (g b) := by
    by_cases t : injective (g true)
    · by_cases f : injective (g false)
      · have a := closed g (fun c => by cases c <;> assumption) z
        rw [hz] at a
        exact False.elim ((by decide : (0 : Nibble)≠1) (a 0 1 rfl))
      exact ⟨false,f⟩
    exact ⟨true,t⟩
  obtain ⟨b,w⟩ := bad
  obtain ⟨p,r⟩ := h (Synth.swap 0 1)
  obtain ⟨q,s⟩ := h (Synth.swap 1 2)
  have e := commute g b w p q (by rw [r];apply swapped) (by rw [s];apply swapped) 0
  rw [r,s] at e
  exact (by decide : Synth.swap 0 1 (Synth.swap 1 2 0)≠Synth.swap 1 2 (Synth.swap 0 1 0)) e

theorem alphabet :
    (∀ f : Table, ∃ p : Trio.Script, p.length=816 ∧ Trio.act p=f) ∧
    (∀ g : Bool → Table, ¬∀ f : Table, ∃ cs : List Bool, eval g cs=f) :=
  ⟨fun f => ⟨Trio.compile f,(Trio.geometry f).1,funext (Trio.correct f)⟩,binary⟩

end Rule30.TagRelay.Apex.Minimal
