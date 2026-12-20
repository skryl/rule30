import Rule30.BobbinRelayRailTwinStageRaceOpposedTwicePulse

/-!
Tick two carries the enable. A forced enable first restores the
whole row at the later gate, allowing either of its two branch
settings to propagate. The natural run chooses its own enable.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def enabled (x : Tape) (n : Nat) (b : Bool) :=
  replace (steps (source x n) 2) (far n) b

def pair (x : Tape) (n : Nat) (b : Bool) :=
  replace (replace x n b) (n+1) b

def edited (x : Tape) (n : Nat) (b c : Bool) :=
  pair (steps (enabled x n b) 555) n c

variable {x y : Tape} {n i j k : Nat} {a b c : Bool}

theorem controlWord (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    drop (steps (source x n) 2) (far n)=Drain.port (j != 1) Drain.base :=
  command (ready hn p h d) (Rec.tail _ _ _)

theorem enable (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (b : Bool) :
    Edge (enabled x n b) (far n) (amount i j) false ∧
    drop (enabled x n b) (far n)=Drain.port b Drain.base := by
  have e : ∀t<far n,steps (source x n) 2 t=enabled x n b t :=
    by intro t ht; exact (if_neg (show t≠far n by omega)).symm
  have v := transport (by unfold far;omega) e (ready hn p h d)
  refine ⟨⟨v.ahead,v.marker⟩,?_⟩
  funext t
  cases t with
  | zero =>
    rw [drop,Nat.add_zero,enabled,replace,if_pos rfl,Drain.port,Guard.pad,Rec.concat,
      if_pos (by decide),Drain.firstBit]
  | succ t =>
    rw [drop,enabled,replace,if_neg (by omega)]
    exact (congrFun (controlWord hn p h d) (t+1)).trans (Drain.common _ _ _ _ (by omega))

theorem ordinary (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    enabled x n (j != 1)=steps (source x n) 2 := by
  have z : steps (source x n) 2 (far n)=(j != 1) :=
    (congrFun (controlWord hn p h d) 0).trans (Drain.firstBit _)
  funext t
  rw [enabled,replace]
  split
  · subst t;exact z.symm
  rfl

theorem active (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (b : Bool) :
    Primed (steps (enabled x n b) 180) (far n+268) pulse
      (15*(if b then amount i j else 0)) (Turn.lead false) ∧
    drop (steps (enabled x n b) 180) (far n+268)=Drain.base := by
  obtain ⟨v,w⟩ := enable hn p h d b
  exact Edge.early (by unfold far;omega) (by unfold amount;omega) v w

theorem selected (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    Primed (steps (source x n) 182) (far n+268) pulse
      (15*output i j) (Turn.lead false) ∧
    drop (steps (source x n) 182) (far n+268)=Drain.base := by
  have z := active hn p h d (j != 1)
  have e : (if (j != 1) then amount i j else 0)=output i j := by
    unfold output
    by_cases t : j=1
    · subst j;rfl
    rw [bne_iff_ne.mpr t,if_neg t];rfl
  rw [ordinary hn p h d,←steps_add,e] at z
  exact z

theorem baseAfter (r : Nat) : drop Drain.base (268*r)=Drain.base := by
  induction r with
  | zero => funext t;rw [drop,Nat.mul_zero,Nat.zero_add]
  | succ r ih =>
    rw [Nat.mul_succ,Rec.split,ih]
    exact (congrArg (fun x => drop x 268) Drain.copies).trans (Rec.tail _ _ _)

theorem west (h : Joint (steps x 2) n i j a) (d : drop x n=Keep.stock tail) :
    drop (steps x 2) (far n)=Drain.base := by
  have e := Keep.select h d
  rw [show far n=n+(174+(898+268*15)) by unfold far;omega,
    Rec.split,e,Keep.port,Guard.pad,Rec.split,Rec.tail,Guard.Stable.repeatable stable,
    tail,Rec.split,Rec.tail,baseAfter]

theorem restore (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    steps (enabled x n true) 555=steps x 2 := by
  obtain ⟨v,w⟩ := enable hn p h d true
  rw [Drain.loadBase] at w
  have q := Renew.prefixTrain (r:=37) v.ahead (by unfold amount;omega)
  have e : drop (steps (enabled x n true) 555) (far n)=Drain.base := by
    rw [Repeat.before,show (555:Nat)=15*37 by rfl,q,w]
    have t := Repeat.packed (train pulse [] 37) Drain.base
    rw [Guard.Stable.repeatable Drain.stable] at t
    exact t
  have u : ∀t<far n,enabled x n true t=passes x 553 t := by
    intro t ht
    rw [enabled,replace,if_neg (by omega)]
    exact left _ _ _ ht
  funext t
  by_cases l : t<far n
  · rw [through u _ _ l,show (555:Nat)=553+2 by decide,steps_add,cancel]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show far n≤t by omega)
  exact congrFun (e.trans (west h d).symm) s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
