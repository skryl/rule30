import Rule30.BobbinLogicTailPrimeEpochSwitchPatch

/-!
After any given decision history, the next control and operand can
take all four values with the same lower cells. In each case retain
the finite prefix *before* the second target. From that initial row,
with arbitrary data from the second target onwards, the same two
writes occur. The gap sites in the four prefixes may differ.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

variable {s a b : Tape} {d i t : Nat} {R : Nat → Nat}

def advance (a : Tape) (i : Nat) := visit false a (16*2^i)

theorem next_gate (s : Tape) (t i : Nat) :
    advance (atGate s t i) i=atGate s t (i+1) := by
  rw [advance,atGate,atGate,←iterate]
  rw [show 16*2^i+stage (t+Chain.delay i)=stage (t+Chain.delay (i+1)) by
    unfold stage
    rw [Chain.gap]
    omega]

/-- The two lower arguments name cell values, not externally supplied
    commands. The last operand is a free raw data bit. -/
def Writes (a : Tape) (i : Nat) (R : Nat → Nat) (x y : Bool) (g : Chain.Signs) :=
  let b := advance a i
  a (R i)=x ∧ a (R (i+1))=y ∧
  Same (R i) b a ∧ b (R i)≠x ∧
  b (R (i+1))=(y ^^ (x ^^ g.a)) ∧
  b (R (i+2))=(a (R (i+2)) ^^ (g.z ^^ ((x ^^ g.l) && (y ^^ g.r))))

theorem from_gate (h : Tower s d R) {g : Chain.Signs} {x y : Bool}
    (p : Chain.Step (bank s R) i t g)
    (c : atGate s t i (R i)=x) (v : atGate s t i (R (i+1))=y) :
    Writes (atGate s t i) i R x y g := by
  obtain ⟨_,a,b⟩ := h.gate t i
  subst x y
  dsimp only [Writes]
  rw [next_gate]
  exact ⟨rfl,rfl,a,b,p.2⟩

theorem Tower.suffix (h : Tower s d R) {g : Chain.Signs} {x y : Bool}
    (e : Same (R (i+2)) a b) (w : Writes b i R x y g) :
    Writes a i R x y g := by
  obtain ⟨c,v,l,r,f,j⟩ := w
  have m := h.grows i
  have n : R (i+1)<R (i+2) := h.grows (i+1)
  have z : Same (R (i+2)) (advance a i) (advance b i) :=
    (retained false _ _ _ _).mpr e
  have u := toggle_same e (time (16*2^i)) 0
  have o : data false a 0=a := Switch.start false a
  have p : data false b 0=b := Switch.start false b
  rw [o,p] at u
  change (advance a i (R (i+2)) ^^ a (R (i+2)))=(advance b i (R (i+2)) ^^ b (R (i+2))) at u
  refine ⟨(e _ (by omega)).trans c,(e _ n).trans v,?_,?_,(z _ n).trans f,?_⟩
  · intro k q
    exact (z _ (by omega)).trans ((l _ q).trans (e _ (by omega)).symm)
  · exact fun eq => r ((z _ (by omega : R i<R (i+2))).symm.trans eq)
  rw [j] at u
  exact (show ∀a b c m : Bool,(a ^^ b)=(c ^^ m ^^ c) → a=(b ^^ m)
    by decide) _ _ _ _ u

/-- All four settings have the *same* earlier raw prefix. A given
    setting may involve extra sites between the three named digits.
    At and above the last digit the common suffix is arbitrary. -/
theorem Tower.fork (h : Tower s d R) (i : Nat) (u : Nat → Bool) :
    ∃g base,∀x y : Bool,∃t<2^(i+2),
      Chain.Past (bank s R) i t u ∧ Same (R i) (atGate s t i) base ∧
      Writes (atGate s t i) i R x y g ∧
      ∀tail,Writes (cut (atGate s t i) (R (i+2)) tail) i R x y g := by
  obtain ⟨g,p,f⟩ := h.live i u
  obtain ⟨q,_,r⟩ := h.encode i u
  refine ⟨g,atGate s q i,fun x y => ?_⟩
  obtain ⟨t,l,a⟩ := f 2 (fun j => if j=0 then x else y)
  obtain ⟨c,v⟩ := (a t).mpr (Nat.mod_eq_of_lt l)
  have b := h.compatible i t q (fun j m => (c j m).trans (r j m).symm)
  have eq : Same (R i) (visit false (program s t) (stage (Chain.delay i)))
      (visit false (program s q) (stage (Chain.delay i))) :=
    (retained false _ _ _ _).mpr b
  rw [program_stage,program_stage] at eq
  have w := from_gate (x:=x) (y:=y) h (p t c) (v 0 (by decide)) (v 1 (by decide))
  exact ⟨t,l,c,eq,w,fun tail => h.suffix (cut_prefix _ _ tail) w⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
