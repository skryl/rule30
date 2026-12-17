import Rule30.LampRenewAlarm

/-!
A fixed test for every switch of site four at consecutive round
boundaries. Each switch feeds a genuine instruction. On a falling
edge the very next command uses the changed value.
-/
namespace Rule30.Quick.LampRenew.Every

open Plan.Packed
open LampLoop (Reuse)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def switch (x : Nat) : Bool := x.testBit 3 ^^ (Quick.next x).testBit 3

/-- Duplicate the observed register bit before the fixed local test.
The second copy need not be observed. -/
def sample (u : Row) : Nat := pack (fun i => if i=1 then u 1 else u (1+↑i)) 12

def alarm (u : Row) := u (-7)=true ∧ u (-6)=true ∧ switch (sample u)=true

def sites : List Int := [-7,-6,1,3,4,5,6,7,8,9,10,11,12]

def Exact (f : Row → Prop) :=
  ∀ x, Ready x → ∀ t, f (run (row x) t) ↔ ∃ i, t=8*i ∧ switch (word x i)=true

theorem localAlarm : Reads sites alarm := by
  intro u v h
  have p : sample u=sample v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [sample,sample,pack_bit,pack_bit]
    by_cases l : i<12
    · by_cases m : i=1
      · simp only [if_pos m,h 1 (by decide)]
      rw [if_neg m,if_neg m,h (1+↑i) (by simp [sites];omega)]
    simp [l]
  rw [alarm,alarm,p,h (-7) (by decide),h (-6) (by decide)]

variable {x : Nat}

theorem starts (h : Ready x) : alarm (row x) ↔ switch x=true := by
  have a : Agree (sample (row x)) x 12 := by
    intro i hi
    rw [sample,pack_bit,decide_eq_true hi,Bool.true_and]
    by_cases m : i=1
    · subst i
      exact h.1.symm
    rw [if_neg m,row,right]
  have b : Agree (Quick.next (sample (row x))) (Quick.next x) 4 := a.sweep
  rw [alarm,and_iff_right (show row x (-7)=true by rfl),
    and_iff_right (show row x (-6)=true by rfl),switch,switch,a 3 (by decide),b 3 (by decide)]

theorem reports (h : Ready x) (t : Nat) :
    alarm (run (row x) t) ↔ ∃ i, t=8*i ∧ switch (word x i)=true := by
  constructor
  · intro f
    have p := h.phase (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at p
    have a := f.1
    have b := f.2.1
    rw [p,left _ _ (by decide)] at a b
    have k : ∀ i : Fin 8, wall i.val 7=true → wall i.val 6=true → i.val=0 := by decide
    have l : t%8=0 := k ⟨t%8,by omega⟩ a b
    have q : t=8*(t/8) := by omega
    refine ⟨t/8,q,(starts (h.stable _)).mp ?_⟩
    rw [←h.round,←q]
    exact f
  rintro ⟨i,rfl,p⟩
  rw [h.round]
  exact (starts (h.stable _)).mpr p

theorem exactAlarm : Exact alarm := fun _ h => reports h

/-- The comparison at the written row puts the previous value back.
It preserves the actual next instruction time. -/
structure Change (u : Row) : Prop where
  old : run u 8 4=(!u 4)
  restored : LampNand.flip (run u 8) 4=u 4
  reuse : Reuse (run u 8) (run u 8 1)
  fall : u 4=true → run u 8 1=true ∧
    (Issue.command (run u 9) ↔ ¬Issue.command (run (LampNand.flip (run u 8)) 1))

theorem change (h : Ready x) (e : switch x=true) : Change (row x) := by
  have p : (Quick.next x).testBit 3=(!x.testBit 3) := by
    unfold switch at e
    cases f : x.testBit 3 <;> cases g : (Quick.next x).testBit 3 <;> simp [f,g] at e ⊢
  have a : run (row x) 8 4=(!row x 4) := by rw [h.pass];exact p
  have r : Reuse (run (row x) 8) (run (row x) 8 1) := by
    rw [h.pass]
    exact LampLoop.reuse h.next rfl
  refine ⟨a,?_,r,?_⟩
  · change (!run (row x) 8 4)=row x 4
    rw [a,Bool.not_not]
  intro b
  have f : run (row x) 8 1=true := by
    rw [h.pass]
    change enable (Quick.next x)=true
    rw [h.update]
    change x.testBit 3=true at b
    simp [operand,nand,b]
  rw [show 9=8+1 by decide,run_add]
  exact ⟨f,r.short f⟩

theorem sound (h : Ready x) {t : Nat} (p : alarm (run (row x) t)) :
    Change (run (row x) t) := by
  obtain ⟨i,rfl,e⟩ := (reports h t).mp p
  rw [h.round]
  exact change (h.stable i) e

end Rule30.Quick.LampRenew.Every
