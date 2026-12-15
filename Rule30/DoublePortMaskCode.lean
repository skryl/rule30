import Rule30.DoublePort

/-!
Every 16-bit mask admits a parity encoding on the same program.
The change in a phase-dependent Boolean offset can account for any
mask of even weight. Adding B parity to the encoding contributes
the odd-weight test A ≠ 0. This is a recoding of C, with no extra
program storage.
-/
namespace Rule30.Double.Mask
open Rotor.Front.Pair.Compass.Four (sweep)

abbrev Table := Fin 16 → Bool

def step (m : Table) (s : State) : State :=
  {s.next with c := s.c-(s.p ^^ m s.a).toNat}

def base (a : Fin 16) := (0x64e5:Nat).testBit a.val

private def delta (m : Table) (i : Nat) :=
  let a : Fin 16 := ⟨i%16,by omega⟩
  base a ^^ m a

private theorem delta_eq (m : Table) (a : Fin 16) :
    delta m a.val=(base a ^^ m a) := by
  unfold delta
  simp only [Nat.mod_eq_of_lt a.isLt]

private def prefixSum (m : Table) : Nat → Bool
  | 0 => false
  | n+1 => prefixSum m n ^^ delta m (n+1)

/-- True when the two tables differ in an odd number of entries. -/
def twist (m : Table) := delta m 0 ^^ prefixSum m 15

def bias (m : Table) (a : Fin 16) :=
  prefixSum m a.val ^^ (twist m && decide (a.val%2=1))

theorem correction (m : Table) (a : Fin 16) :
    (bias m a ^^ bias m (State.down a) ^^ (twist m && decide (a≠0)))=
      (base a ^^ m a) := by
  rw [← delta_eq]
  by_cases e : a=0
  · subst a
    change ((false ^^ (twist m && false)) ^^
      (prefixSum m 15 ^^ (twist m && true)) ^^ (twist m && false))=delta m 0
    unfold twist
    exact (show ∀ u v : Bool, ((false ^^ ((u ^^ v) && false)) ^^
      (v ^^ ((u ^^ v) && true)) ^^ ((u ^^ v) && false))=u by decide) _ _
  obtain ⟨n,h⟩ : ∃ n, a.val=n+1 := ⟨a.val-1,by omega⟩
  have d : (State.down a).val=n := by unfold State.down;dsimp;omega
  rw [bias,bias,d,h,prefixSum,decide_eq_true e,
    show decide ((n+1)%2=1)=(!decide (n%2=1)) by
      by_cases a : n%2=1 <;> simp [a] <;> omega]
  exact (show ∀ u v w p : Bool, ((u ^^ v ^^ (w && !p)) ^^
    (u ^^ (w && p)) ^^ (w && true))=v by decide) _ _ _ _

def adjust (m : Table) (u : Port) : Port :=
  {u with q := u.q ^^ bias m u.a ^^ (twist m && u.p)}

def port (m : Table) (s : State) := adjust m s.port
def code (m : Table) (s : State) := (port m s).code

theorem p_step (m : Table) (s : State) :
    (step m s).p=(s.p ^^ decide (s.a≠0)) := s.parities.1

theorem q_step (m : Table) (s : State) :
    (step m s).q=(s.q ^^ (s.p ^^ m s.a)) := by
  change decide ((s.c-(s.p ^^ m s.a).toNat)%2=1)=(s.q ^^ (s.p ^^ m s.a))
  cases (s.p ^^ m s.a) <;> by_cases h : s.c%2=1 <;> simp [State.q,h] <;> omega

theorem advance (m : Table) (s : State) :
    port m (step m s)=(port m s).next := by
  change Port.mk (State.down s.a) (step m s).p
    ((step m s).q ^^ bias m (State.down s.a) ^^ (twist m && (step m s).p)) =
    Port.mk (State.down s.a) (s.p ^^ decide (s.a≠0))
      ((s.q ^^ bias m s.a ^^ (twist m && s.p)) ^^ (s.p ^^ base s.a))
  rw [p_step,q_step]
  congr 1
  exact (show ∀ b f g p q t v w : Bool, (f ^^ g ^^ (t && b))=(v ^^ w) →
      (q ^^ (p ^^ w) ^^ g ^^ (t && (p ^^ b)))=
        ((q ^^ f ^^ (t && p)) ^^ (p ^^ v)) by decide +kernel)
    _ _ _ _ _ _ _ _ (correction m s.a)

theorem code_step (m : Table) (s : State) :
    sweep 1 (code m s) 64=code m (step m s) := by
  rw [code,code,advance,Port.step]

theorem code_lead (m : Table) (s : State) :
    2^27≤code m s ∧ code m s<2^28 := (port m s).lead

/-- One signed representative gives access to all verified header facts. -/
def represent (m : Table) (s : State) : State :=
  ⟨s.a,s.b,(port m s).q.toNat⟩

theorem same (m : Table) (s : State) :
    (represent m s).code=code m s := by
  have a : (represent m s).q=(port m s).q := by
    change decide (((port m s).q.toNat:Int)%2=1)=(port m s).q
    cases (port m s).q <;> decide
  change (Port.mk s.a s.p (represent m s).q).code=_
  rw [a]
  rfl

theorem code_period (m : Table) (s : State) :
    sweep 1 (code m s) 2048=code m s := by
  rw [← same]
  exact State.period _

theorem code_clean (m : Table) (s : State) (d : Fin 28) :
    (sweep 1 (code m s) (1968-d.val) >>> d.val)%512≠167 := by
  rw [← same]
  exact State.clean _ _

end Rule30.Double.Mask
