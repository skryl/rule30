import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckResult

/-!
On the marked branch U(x) enters at phase one or three and
appends an exact copy of itself. Unmarked reads at phases zero
and two both append A. The initial selections use the same C
letters and phase-four and phase-five rules as Echo.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def program : CTS.Program where
  size := 12
  positive := by decide
  rules i := if i.val=4 then A++P else if i.val=5 then P++P
    else if i.val=3 then P
    else if i.val=6 ∨ i.val=10 ∨ i.val=11 then [] else A

abbrev Config := CTS.Config program
def cfg (g : Nat) (w : Tape) : Config := ⟨Payload.Tag.place g,w⟩
def after (c : Config) := iterateSource CTS.next c
def source (w : Tape) := after (CTS.initial program w)

variable {g i : Nat}

theorem plus (c : Config) (m j : Nat) : after c (m+j)=after (after c m) j := by
  unfold after
  induction m generalizing c with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem readBit (g : Nat) (w u : Tape) (prev : i<w.length) :
    (after (cfg g (w++u)) i).tape.head?=w[i]? := by
  have e (p : Fin 12) (w u : Tape) (l : i<w.length) :
      (after ⟨p,w++u⟩ i).tape.head?=w[i]? := by
    clear prev
    induction i generalizing p u w with
    | zero =>
      cases w with
      | nil => contradiction
      | cons => rfl
    | succ i ih =>
      cases w with
      | nil => contradiction
      | cons a w =>
        rw [List.length_cons] at l
        change (after (CTS.next ⟨p,a::(w++u)⟩) i).tape.head?=w[i]?
        rw [CTS.next]
        cases a
        · exact ih _ _ _ (by omega)
        simp only [if_true,List.append_assoc]
        exact ih _ _ _ (by omega)
  exact e _ _ _ prev

theorem first (e : g%2=0) (x : Bool) (w : Tape) :
    after (cfg g (C x++w)) 6=cfg (g+1) (w++(U x++P)) := by
  rw [cfg,cfg,(even e).1,(even e).2]
  cases x <;> rfl

theorem second (e : g%2=0) (b x : Bool) (w : Tape) :
    after (cfg g (pack b (U x++w))) 6=cfg (g+1) (pack b (w++U (b && x))) := by
  rw [cfg,cfg,(even e).1,(even e).2]
  cases b <;> cases x <;> rfl

theorem padding (e : g%2=1) (b : Bool) (w : Tape) :
    after (cfg g (pack b (P++w))) 6=cfg (g+1) (pack b (w++A)) := by
  rw [cfg,cfg,(odd e).1,(odd e).2]
  cases b <;> simp [after,iterateSource,pack,Payload.Tag.pack,CTS.next,program,P,U,A]
  all_goals exact of_decide_eq_true rfl

theorem last (e : g%2=1) (b : Bool) (w : Tape) :
    after (cfg g (pack b (A++w))) 6=
      cfg (g+1) (pack b (if b then w++A else w)) := by
  rw [cfg,cfg,(odd e).1,(odd e).2]
  cases b <;> simp [after,iterateSource,pack,Payload.Tag.pack,CTS.next,program,U,A,P]
  all_goals exact of_decide_eq_true rfl

def writes (c : Config) (w : Tape) := c.tape.head?=some true ∧
    program.rules c.phase=w ∧ (CTS.next c).tape=c.tape.tail++w

theorem add_first (e : g%2=0) (x : Bool) (w : Tape) :
    writes (after (cfg g (C x++w)) (if x then 5 else 4)) (U x++P) := by
  rw [cfg,(even e).1]
  cases x <;> exact ⟨rfl,rfl,rfl⟩

theorem add_second (e : g%2=0) (b x : Bool) (w : Tape) :
    writes (after (cfg g (pack b (U x++w))) ((if x then 2 else 0)+b.toNat)) (U (b && x)) := by
  rw [cfg,(even e).1]
  cases b <;> cases x <;> exact ⟨rfl,rfl,rfl⟩

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
