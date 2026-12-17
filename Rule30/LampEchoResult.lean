import Rule30.LampEchoRepeat
import Rule30.LampEchoLimit

/-!
Two rows with the same accepted truth value. One raw cell selects
different sequences of instruction times on the same clock. The first
copy of a freshly written register is sufficient to redirect the
second decision. No such replacement is made on the ordinary run.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

variable (b : Bool) (u : Nat)

theorem comparison (s v : Bool) :
    let r := front b u s
    let w := run r 8
    let z := set w 1 v
    Beat r s ∧ r 4=s ∧ (Issue.command (run r 1) ↔ s=false) ∧
    w 1=s ∧ w 2=s ∧ w 4=s ∧ z 1=v ∧ z 2=s ∧ z 4=s ∧
    run z 16 3=(!v) ∧ run z 17 3=v ∧ run z 17 4=v ∧ Echo (run z 16) s v := by
  obtain ⟨a,c,d⟩ := writes b u s
  obtain ⟨e,f,g⟩ := secondInputs b u s v
  rw [back,←run_add] at f g
  exact ⟨firstBeat b u s,(firstInputs b u s).1,firstCommand b u s,a,c,d,rfl,c,d,
    e,f,g,echo b u s v⟩

theorem untouched :
    let y := input b u
    y 923=b ∧ run y 4274 20=b ∧ Beat (run y 4319) b ∧
    run y 4319 4=b ∧ (Issue.command (run y 4320) ↔ b=false) ∧
    run y 4327 1=b ∧ run y 4327 2=b ∧ run y 4327 4=b ∧
    Echo (run y 4343) b b ∧
    run y 4344 3=b ∧ run y 4344 4=b ∧
    run y 4351 1=(!b) ∧ run y 4351 2=(!b) ∧
    run y 4359 1=b ∧ run y 4359 2=b ∧
    run y 4367 1=true ∧ run y 4367 2=true := by
  have c := firstCommand b u b
  rw [frontFree,←run_add] at c
  have f := (firstInputs b u b).1
  rw [frontFree] at f
  have l := writes b u b
  rw [storedFree] at l
  have m := firstBeat b u b
  rw [frontFree] at m
  have p := echo b u b b
  rw [backFree] at p
  obtain ⟨g,h⟩ := (secondInputs b u b b).2
  rw [backFree,←run_add] at g h
  have a := p.first.copies
  have d := p.restored
  have e := p.result
  rw [←run_add] at a d e
  rw [show (!b || b)=true by cases b <;> decide] at e
  exact ⟨by rw [initial,if_pos rfl],present b u,m,f,c,l.1,l.2.1,l.2.2,p,g,h,
    a.1,a.2,d.1,d.2,e⟩

private theorem timing : ∀ b : Bool, ∀ i : Fin 13,
    LampNand.transferOf false (word (result b) i.val)=true ↔
    i.val=3 ∨ (i.val=7 ∧ b=false) ∨ (i.val=10 ∧ b=true) ∨ (i.val=11 ∧ b=false) :=
  by decide +kernel

theorem calendar (t : Nat) (l : t≤4359) :
    LampRelay.literal.fires (run (input b u) t) ↔
    t=4287 ∨ (t=4319 ∧ b=false) ∨ (t=4343 ∧ b=true) ∨ (t=4351 ∧ b=false) := by
  have step (i : Nat) (h : i<13) :
      LampNand.transferOf false (word (memory b u) i)=true ↔
      i=3 ∨ (i=7 ∧ b=false) ∨ (i=10 ∧ b=true) ∨ (i=11 ∧ b=false) := by
    have e := words i (k:=5) ((headword b u).smaller (by omega))
    have q := timing b ⟨i,h⟩
    unfold LampNand.transferOf transfer enable augend addend
    rw [e 0 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)]
    exact q
  rw [input,LampRelay.low,and_iff_right (accepts b)]
  change (∃ i, t=4263+8*i ∧ LampNand.transferOf false (word (memory b u) i)=true) ↔ _
  constructor
  · rintro ⟨i,e,d⟩
    rw [step i (by omega)] at d
    rcases d with d|⟨d,q⟩|⟨d,q⟩|⟨d,q⟩
    · exact .inl (by omega)
    · exact .inr (.inl ⟨by omega,q⟩)
    · exact .inr (.inr (.inl ⟨by omega,q⟩))
    exact .inr (.inr (.inr ⟨by omega,q⟩))
  intro d
  rcases d with d|⟨d,q⟩|⟨d,q⟩|⟨d,q⟩
  · exact ⟨3,d,(step 3 (by decide)).mpr (.inl rfl)⟩
  · exact ⟨7,d,(step 7 (by decide)).mpr (.inr (.inl ⟨rfl,q⟩))⟩
  · exact ⟨10,d,(step 10 (by decide)).mpr (.inr (.inr (.inl ⟨rfl,q⟩)))⟩
  exact ⟨11,d,(step 11 (by decide)).mpr (.inr (.inr (.inr ⟨rfl,q⟩)))⟩

theorem encoded (w : List Bool) :
    (LampRelay.code 0 14).row (true::b::w)=input b (Seven.Jump.saved w) :=
  LampRelay.encoded _ _ _ _ _

end Rule30.Quick.LampEcho
