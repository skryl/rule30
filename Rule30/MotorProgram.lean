import Rule30.MotorProgramSignal

/-!
A single fixed site reports the value of an arbitrary three-input truth
table. A true output first completes the signal at tick 847. A false
output or a single diagnostic flip of the stored result is silent forever.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
open Signal (heard matchAt)

theorem before :
    ∀ r : Bool, ∀ i : Fin 297, let s := if r then highTrace else lowTrace
      ¬(s.testBit i.val=true ∧ s.testBit (i.val+1)=false ∧
          s.testBit (i.val+11)=false) := by decide +kernel

/-- The signal uses ticks 836, 837 and 847. No earlier triple matches. -/
theorem first (m : Mask) (j : Input) (u : Nat) :
    let x := launch m j u
    (matchAt x 836 ↔ answer m j=true) ∧ ∀ t<836, ¬matchAt x t := by
  dsimp only
  constructor
  · rw [show (836:Nat)=539+297 by decide,Signal.delay,matchAt,
      trace _ _ _ _ (by decide),trace _ _ _ _ (by decide),trace _ _ _ _ (by decide)]
    cases answer m j <;> decide +kernel
  · intro t lt hit
    have ge := Signal.afterDecision (prepared 19 _) (by decide) (live49 m j u) hit
    rw [show t=539+(t-539) by omega,Signal.delay,matchAt,
      trace _ _ _ _ (by omega),trace _ _ _ _ (by omega),trace _ _ _ _ (by omega)] at hit
    exact before (answer m j) ⟨t-539,by omega⟩ hit

/-- A continuously armed one-site detector, independent of both the mask
and its input. The rejecting case is unbounded in time. -/
theorem autonomous (m : Mask) (j : Input) (u : Nat) :
    heard (launch m j u) ↔ m.val.testBit j.val=true := by
  constructor
  · rintro ⟨t,hit⟩
    have ge := Signal.afterDecision (prepared 19 _) (by decide) (live49 m j u) hit
    rw [show t=539+(t-539) by omega,Signal.delay] at hit
    have event := (Signal.exactSignal (incoming m j u) (by decide)).mp ⟨_,hit⟩
    change answer m j=true
    cases h : answer m j with
    | true => rfl
    | false =>
      have e := final_prefix m j u
      rw [h,if_neg (by decide)] at e
      exact False.elim (escape (w:=lastWord m j u) (by omega) event)
  · exact fun high => ⟨836,(first m j u).1.mpr high⟩

/-- Compile the function before choosing the operand or the suffix. -/
def truthMask (f : Input → Bool) : Mask :=
  ⟨Plan.Packed.pack (fun i => if h : i<8 then f ⟨i,h⟩ else false) 8,
    Plan.Packed.pack_lt _ _⟩

theorem programmable (f : Input → Bool) :
    let m := truthMask f
    program m < 2^13 ∧ ∀ (j : Input) (u : Nat),
      run (launch m j u) 396 164=f j ∧ (heard (launch m j u) ↔ f j=true) := by
  dsimp only
  refine ⟨program_lt _,?_⟩
  intro j u
  have eq : answer (truthMask f) j=f j := by
    simp [answer,truthMask,Plan.Packed.pack_bit,j.isLt]
  refine ⟨(output _ _ _).2.2.2.trans eq,?_⟩
  rw [autonomous,←answer,eq]

/-- The edited row is another valid launch, with just one bit altered. -/
def changed (m : Mask) (j : Input) (u : Nat) :=
  flipAt true 164 (run (launch m j u) 396)

theorem no_return (m : Mask) (j : Input) (u : Nat) :
    ¬heard (changed m j u) := by
  have h := (stored m j u).edit 79
  have l := h.pending (k:=12) (certificate j).diagnostic
  have q := h.travel (n:=223) (k:=12)
  have e : word (change true 79 (load (saved m j u))) 12 % 128=102 :=
    q.uniform (by decide) (certificate j).escaped
  rw [changed,at396,start,show (164:Int)=55+30+↑(79:Nat) by decide,flipped]
  rintro ⟨t,hit⟩
  have r := prepared 55 (change true 79 (load (saved m j u)))
  have ge := Signal.afterDecision r (by decide) l hit
  rw [show t=11*12+(t-11*12) by omega,Signal.delay] at hit
  have late := (r.passes (by decide) l).1
  have event := (Signal.exactSignal late (by decide)).mp ⟨_,hit⟩
  exact escape (by omega) event

def diagnostic (m : Mask) (j : Input) (u t : Nat) :=
  if t<396 then run (launch m j u) t 0 else run (changed m j u) (t-396) 0

/-- Flip just site 164 at the eighteenth return. No match can occur,
including triples that straddle the time of the intervention. -/
theorem suppressed (m : Mask) (j : Input) (u t : Nat) :
    let s := diagnostic m j u
    ¬(s t=true ∧ s (t+1)=false ∧ s (t+11)=false) := by
  have early (k : Nat) (le : k≤406) :
      diagnostic m j u k=run (launch m j u) k 0 := by
    rw [diagnostic]
    split
    · rfl
    rename_i h
    conv => rhs; rw [show k=396+(k-396) by omega,run_add]
    apply light_cone
    intro p _ hp
    rw [changed,flipAt,decide_eq_false (show ¬p=164 by omega),Bool.and_false,Bool.xor_false]
  dsimp only
  intro hit
  by_cases lt : t<396
  · rw [early t (by omega),early (t+1) (by omega),early (t+11) (by omega)] at hit
    exact (first m j u).2 t (by omega) hit
  have late (k : Nat) (le : 396≤k) :
      diagnostic m j u k=run (changed m j u) (k-396) 0 := if_neg (by omega)
  rw [late t (by omega),late (t+1) (by omega),late (t+11) (by omega),
    show t+1-396=t-396+1 by omega,show t+11-396=t-396+11 by omega] at hit
  exact no_return m j u ⟨t-396,hit⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
