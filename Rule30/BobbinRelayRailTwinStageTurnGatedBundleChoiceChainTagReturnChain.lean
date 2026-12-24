import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnCarry

/-!
After the second tape is read, a translated later view on exactly
the same periodic stock admits a new weighted dividend. The timing
uses the two first lows. The phase choice is finite. There is no
tape edit. The suffix length condition for using this same command
bank is exposed separately.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

variable {x : Row} {p : CTS.Program} {r : Fin p.size} {b c : Bool}
  {w v : List Bool} {k a G : Nat}

def Marks (x : Row) (p : CTS.Program) (G k a : Nat) :=
  trigger x 0 G (radix p) k ∧ width p≤k ∧
  (∀i<a,word x p 0 G k i=true) ∧ word x p 0 G k a=false

def next (x : Row) (p : CTS.Program) (G k a : Nat) :=
  port x G (radix p) k a (digitAt p (k%width p))

theorem agrees {t z : Nat} (u : Marks x p G k a) (l : Marks x p G t z) : k=t ∧ a=z := by
  have e := unique u.1 l.1
  subst t
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy a z with h|h|h
  · have v := l.2.2.1 a h;rw [u.2.2.2] at v;contradiction
  · exact h
  have v := u.2.2.1 z h;rw [l.2.2.2] at v;contradiction

theorem emits (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v) :
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    Marks x p (range p w.length) (address (p:=p) r b w) (number (CTS.next y).tape) := by
  obtain ⟨u,t⟩ := readLive h
  have m := t _ u
  have s := (m.suffix c v e).2.2.2.2
  refine ⟨u,?_,?_,?_⟩
  · apply Nat.le_of_not_gt
    intro l
    have z := m.first.mp l
    unfold CTS.halted at z
    rw [e] at z;contradiction
  · intro i l
    exact (s i (Nat.le_of_lt l)).trans (bne_iff_ne.mpr (Nat.ne_of_lt l))
  exact (s _ (Nat.le_refl _)).trans (bne_self_eq_false _)

theorem carry (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v)
    (m : Marks x p (range p w.length) k a) :
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    let z := next x p (range p w.length) k a
    Live z p w.length y.phase c v := by
  let y := CTS.next (p:=p) ⟨r,b::w⟩
  let t := address (p:=p) r b w
  obtain ⟨rfl,rfl⟩ := agrees (emits h e) m
  have q := (selected (p:=p) r b w c v e).2.1
  have l : digitAt p (t%width p)<radix p := by rw [q];exact small (p:=p) _ _
  have z := reopen (legal p w.length) l h (number (CTS.next y).tape)
  have eq : y=⟨y.phase,c::v⟩ := by
    change y.tape=c::v at e
    rw [←e]
  have a : radix p*number (CTS.next y).tape+digitAt p (t%width p)=address (p:=p) y.phase c v := by
    rw [q]
    conv => lhs;lhs;rhs;rw [eq]
    rfl
  rw [a] at z
  exact z

/-- The next slot is already reachable, even when the length changed.
Its *append payment* still uses the old bank's length parameter. -/
theorem nextTrigger (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v)
    (m : Marks x p (range p w.length) k a) :
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    let G := range p w.length
    trigger (next x p G k a) 0 G (radix p) (address (p:=p) y.phase c v) :=
  visible (carry h e m)

theorem reuse (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v)
    (m : Marks x p (range p w.length) k a) (l : w.length=v.length) :
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    let G := range p w.length
    ∀t,trigger (next x p G k a) 0 G (radix p) t →
      Complete (next x p G k a) 0 G v.length t (CTS.next y) := by
  let y := CTS.next (p:=p) ⟨r,b::w⟩
  have z := carry h e m
  have q : Live (next x p (range p w.length) k a) p v.length y.phase c v := by
    rw [←l]
    exact z
  have f := (readLive q).2
  have eq : (⟨y.phase,c::v⟩ : CTS.Config p)=y := by
    change y.tape=c::v at e
    rw [←e]
  change ∀t,trigger (next x p (range p w.length) k a) 0 (range p v.length) (radix p) t →
    Complete (next x p (range p w.length) k a) 0 (range p v.length) v.length t
      (CTS.next (p:=p) ⟨y.phase,c::v⟩) at f
  rw [eq] at f
  simpa only [←l] using f

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
