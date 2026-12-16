import Rule30.PentaSwitchSplice

/-! The first generated bit branches before the producer of the
report. One further physical edit at the report itself reverses
the stationary outcome on each of the four resulting trajectories. -/
namespace Rule30.Penta.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Verdict pair)
set_option Elab.async false

theorem firstHead (p b f : Bool) :
    observer (branch p b f) 2=⟨4,72⟩ ∧ branch p b f 187 227394=(b ^^ f) := by
  have d : observer (branch p b f) 2=⟨4,72⟩ := (trajectory p b f 2).trans (firstDate p _)
  have e : view (branch p b f) (observer (branch p b f) 2).date 2=
      (tape p (b ^^ f) 2).head?.getD false := head p b f 2
  rw [d,(born p _).1] at e
  exact ⟨d,e⟩

theorem secondHead (p b f : Bool) :
    observer (branch p b f) 5=⟨6,640⟩ ∧ branch p b f 1323 228524=output p (b ^^ f) := by
  have d : observer (branch p b f) 5=⟨6,640⟩ := (trajectory p b f 5).trans (secondDate p _)
  have e : view (branch p b f) (observer (branch p b f) 5).date 5=
      (tape p (b ^^ f) 5).head?.getD false := head p b f 5
  rw [d,(born p _).2.2.2] at e
  exact ⟨d,e⟩

theorem changeDates (p b f : Bool) :
    observer (branch p b f) 3=(if b ^^ f then ⟨5,200⟩ else ⟨4,104⟩) ∧
    observer (branch p b f) 4=(if b ^^ f then ⟨6,512⟩ else ⟨5,272⟩) := by
  rw [trajectory p b f ⟨3,by decide⟩,trajectory p b f ⟨4,by decide⟩]
  cases p <;> cases b <;> cases f <;> decide +kernel

def block (p b f : Bool) (k : Nat) :=
  Needle.write (program p) (view (branch p b f)) k (observer (branch p b f) k)

theorem issued (p b f : Bool) :
    let q := b ^^ f
    block p b f 2=(if q then [false] else []) ∧
    block p b f 3=[true] ∧
    block p b f 4=(if q then [] else [p]) := by
  have z (i : Fin 6) : block p b f i.val=Veil.issue (program p) i.val
      ((tape p (route b f i.val) i.val).head?.getD false) := by
    rw [block,Needle.write,Needle.head,head]
  rw [z ⟨2,by decide⟩,z ⟨3,by decide⟩,z ⟨4,by decide⟩]
  cases p <;> cases b <;> cases f <;> decide +kernel

def producer (b : Bool) : Fin 5 := if b then 3 else 4

theorem generation (p b f : Bool) :
    let q := b ^^ f
    let i := (producer q).val
    let A := branch p b f
    (observer A i).extent=5 ∧ (observer A (i+1)).extent=6 ∧
      block p b f i=[output p q] ∧ view A (Needle.due i 6) 5=output p q := by
  dsimp only
  let k := producer (b ^^ f)
  have a : (observer (branch p b f) k.val).extent=5 ∧
      (observer (branch p b f) (k.val+1)).extent=6 := by
    rw [trajectory p b f ⟨k.val,by omega⟩,trajectory p b f ⟨k.val+1,by omega⟩]
    cases p <;> cases b <;> cases f <;> decide +kernel
  refine ⟨a.1,a.2,?_,?_⟩
  · have g := issued p b f
    dsimp only at g
    by_cases q : (b ^^ f)=true
    · rw [q];cases p <;> exact g.2.1
    have e : (b ^^ f)=false := by simp [q]
    rw [e] at g ⊢
    cases p <;> exact g.2.2
  have h := (write p b f k).2.2 5 (by rw [a.1];decide) (by rw [a.2];decide)
  rw [a.2] at h
  exact h.trans (by cases p <;> cases b <;> cases f <;> decide)

theorem station (p b f : Bool) :
    (∃v,pair (fun u => branch p b f u 2) v) ↔
      Halts CTS.next CTS.halted (redirected p b f) := by
  have h := signal p b f false
  rw [single,Bool.xor_false] at h
  rw [h.detects,redirectedHalts,Bool.not_eq_true']

theorem alarm (p b : Bool) : Column.detects (row p b) ↔ Halts CTS.next CTS.halted (initial p b) := by
  have h := station p b false
  rw [ordinary,redirectedHalts,Bool.xor_false] at h
  rw [halts]
  exact h

theorem reversed (p b f : Bool) :
    (∃v,pair (fun u => film p b f true u 2) v) ↔
      ¬Halts CTS.next CTS.halted (redirected p b f) := by
  rw [(signal p b f true).detects,redirectedHalts]
  cases output p (b ^^ f) <;> decide

theorem causal (p b f g : Bool) :
    let q := b ^^ f
    tape p b 2=[b,true] ∧ branch p b f 187 227394=q ∧
    tape p q 5=[output p q] ∧ branch p b f 1323 228524=output p q ∧
    (Column.detects (row p b) ↔ Halts CTS.next CTS.halted (initial p b)) ∧
    ((∃v,pair (fun u => branch p b f u 2) v) ↔ Halts CTS.next CTS.halted (redirected p b f)) ∧
    Verdict (fun u => film p b f g u 2) (!(output p q ^^ g)) 461467 :=
  ⟨(born p b).1,(firstHead p b f).2,(born p _).2.2.2,(secondHead p b f).2,
    alarm p b,station p b f,signal p b f g⟩

/-- The installation is NOR on the logical bits and AND on the
physical input pins, which use negative polarity. -/
theorem gate (p b : Bool) : Column.detects (row p b) ↔
    row p b 227202=true ∧ row p b 227210=true := by
  rw [alarm,halts,pins p b 227202,pins p b 227210,if_pos rfl,if_neg (by decide),if_pos (by decide)]
  cases p <;> cases b <;> decide

/-- A one-bit program change selects whether the first contact can
change the second and the ultimate stationary decision. -/
theorem control (p b : Bool) :
    ((branch p b false 1323 228524≠branch p b true 1323 228524) ↔ p=false) ∧
    ((film p b false false 7090 227190≠film p b true false 7090 227190) ↔ p=false) := by
  rw [(secondHead p b false).2,(secondHead p b true).2,reaches,reaches]
  cases p <;> cases b <;> decide

end Rule30.Penta.Switch
