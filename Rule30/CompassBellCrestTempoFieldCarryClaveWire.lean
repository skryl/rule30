import Rule30.CompassBellCrestTempoFieldCarryClaveFront

/-! Propagation from the site-two gate is automatic in any receiver whose eastern half obeys Rule 30. Diagnostic changes at zero and one also leave that half unedited. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def Cable (r : Nat → Row) :=
  (∀i : Nat,3≤i → r 0 i=base i) ∧ ∀t (i : Nat),3≤i → r (t+1) i=Rule30.step (r t) i

def Carries (r : Nat → Row) (j : Nat) (b : Bool) :=
  ∀i : Nat,2≤i → i<26 →
    (∀t,t<tick j+i → r t i=run base t i) ∧
    r (tick j+i) i=(run base (tick j+i) i ^^ b)

variable {r : Nat → Row} {w : Word} {i j t : Nat} {b : Bool} {d : Edits}

theorem Cable.transmit (g : Cable r)
    (h : ∀t,t<answer j → r t 2=run base t 2)
    (a : r (answer j) 2=(run base (answer j) 2 ^^ b)) :
    Carries r j b := by
  have k (t i : Nat) (l : 2≤i) :
      (t<tick j+i → r t i=run base t i) ∧
      (t=tick j+i → r t i=(run base t i ^^ b)) := by
    induction t generalizing i with
    | zero =>
      by_cases e : i=2
      · subst i;exact ⟨fun q => h _ q,by omega⟩
      exact ⟨fun _ => g.1 _ (by omega),by omega⟩
    | succ t ih =>
      by_cases e : i=2
      · subst i
        exact ⟨fun q => h _ q,fun q => by rw [q];exact a⟩
      rw [g.2 _ _ (by omega),run,Rule30.step,Rule30.step,localRule,localRule,
        show (↑i:Int)-1=↑(i-1:Nat) by omega,show (↑i:Int)+1=↑(i+1:Nat) by omega]
      constructor
      · intro q
        rw [(ih (i-1) (by omega)).1 (by omega),(ih i l).1 (by omega),
          (ih (i+1) (by omega)).1 (by omega)]
      intro q
      rw [(ih (i-1) (by omega)).2 (by omega),(ih i l).1 (by omega),
        (ih (i+1) (by omega)).1 (by omega)]
      exact Bool.xor_right_comm _ _ _
  exact fun i l _ => ⟨fun t => (k t i l).1,(k _ i l).2 rfl⟩

theorem cable (w : Word) (d : Edits) : Cable (diagnostic w d) := by
  simp only [diagnostic,install]
  constructor
  · intro i l;exact east w 0 i (by omega)
  intro t i l
  have q (k : Int) (a : 2≤k) :
      alter (prep (ideal w 0) d t) 0 (editAt d t).1 k=trial (ideal w 0) d t k := by
    rw [alter,if_neg (by omega)]
    cases t
    · rfl
    rw [trial,prep,alter,if_neg (by omega)]
  rw [trial,Rule30.step,Rule30.step,q _ (by omega),q _ (by omega),q _ (by omega)]

theorem carries (h : free w d j) : Carries (diagnostic w d) j (updated w d j) := by
  apply (cable w d).transmit (fun _ => regular h)
  rw [answer,response _ _ (fun _ b => earlier h b),deliver]

theorem Driven.carries (g : Driven r w) (h : Earlier w j) : Carries r j (symbol w j) :=
  fun i _ l => ⟨fun t => (g _ h).1 t i l,(g _ h).2 i (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
