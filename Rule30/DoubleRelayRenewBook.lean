import Rule30.DoubleRelayRenewCode

/-! Every transition table entry satisfies the cyclic tag deletion
law, even for pairs never reached from a given starting word. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (f : Route)

theorem localStep (i : Nat) (q : State) :
    (page s f i q=[] ↔ q=0) ∧
      Serial.pop (Badge.rule (tag s.later f) i) (page s f i q)=page s f (i+1) (move s.later f i q) := by
  let k := i/phases s.later
  let p := i%phases s.later
  let w := get p q
  have u : p<phases s.later := Nat.mod_lt _ (Dial.pos s)
  have e : i=Dial.atTurn s k p := (Nat.div_add_mod _ _).symm
  have a : q=ticket p w := (encodeTicket p q).symm
  obtain ⟨b,c,d⟩ := shapes s f k p w u
  rw [e,a,b,c,d,progress _ _ _ _ _ u,emptyTicket]
  cases w with
  | none => exact ⟨by simp [text],rfl⟩
  | some y =>
    have g := advance _ _ f y (Fresh.old_length s k) p u
    exact ⟨iff_of_false g.1 (by simp),g.2⟩

def book : Badge.Book (tag s.later f) where
  word := page s f
  move := move s.later f
  empty i q := (localStep s f i q).1
  pop i q := (localStep s f i q).2

theorem repeats : (book s f).Periodic (phases s.later) (phases s.later) := by
  refine ⟨Dial.pos s,?_⟩
  intro i l
  have a := Nat.div_pos l (Dial.pos s)
  have b := Nat.div_pos (show phases s.later≤i+phases s.later by omega) (Dial.pos s)
  constructor <;> funext q <;> simp [book,page,move,Fresh.old,
    show i/phases s.later≠0 by omega,show (i+phases s.later)/phases s.later≠0 by omega]

theorem atRound (z : Bits) (k p : Nat) (l : p<phases s.later) :
    (book s f).state (pack z) (Dial.atTurn s k p)=ticket p (spin f z k) := by
  have inside (j : Nat)
      (a : (book s f).state (pack z) (Dial.atTurn s j 0)=ticket 0 (spin f z j))
      (i : Nat) (b : i<phases s.later) :
      (book s f).state (pack z) (Dial.atTurn s j i)=ticket i (spin f z j) := by
    induction i with
    | zero => exact a
    | succ i ih =>
      rw [show Dial.atTurn s j (i+1)=Dial.atTurn s j i+1 by unfold Dial.atTurn;omega,
          Badge.Book.state,ih (by omega)]
      change move _ _ _ _=_
      rw [(shapes s f j i _ (by omega)).2.1,transition,if_neg (by omega)]
  apply inside _ _ _ l
  induction k with
  | zero => rw [Dial.atTurn,Nat.mul_zero,spin];rfl
  | succ k ih =>
    let j := phases s.later-1
    have u : j<phases s.later := by have := Dial.pos s;unfold j;omega
    have a : j+1=phases s.later := by unfold j;omega
    rw [show Dial.atTurn s (k+1) 0=Dial.atTurn s k j+1 by
        unfold Dial.atTurn;rw [Nat.mul_succ];omega,
        Badge.Book.state,inside k ih j u]
    change move _ _ _ _=_
    rw [(shapes s f k j _ u).2.1,transition,if_pos a,spin]

theorem beginRound (z : Bits) (k : Nat) :
    (book s f).state (pack z) (phases s.later*k)=ticket 0 (spin f z k) :=
  atRound _ _ _ _ _ (Dial.pos s)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
