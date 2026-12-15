import Rule30.QuickStopTandemTape

/-! The two one-site controls retain all queue bits on the command
where they act. Site 43 records each result in turn, and sites 29
and 43 retain both results simultaneously. -/
namespace Rule30.Quick.Stop.Free.Port.Tandem

theorem one_write (a b : Bool) :
    tape (command a b 1)=[true,false,true,false] ∧
    head (command a b 1)=true ∧ append (command a b 1)=a ∧
    tape (command a b 2)=([false,true,false] ++ if a then code else []) := by
  have l := (bound a b).1
  have v := measured (a:=a) (b:=b) (j:=1) (by omega)
  have u := measured (a:=a) (b:=b) (j:=2) (by omega)
  rw [v.1,(v.2.2.2 (by omega)).1,(v.2.2.2 (by omega)).2,u.1]
  cases a <;> cases b <;> decide

theorem two_write (a b : Bool) :
    tape (command a b 3)=([true,false] ++ if a then code else []) ∧
    head (command a b 3)=true ∧ append (command a b 3)=b ∧
    tape (command a b 4)=([false] ++ (if a then code else []) ++ if b then code else []) := by
  have l := (bound a b).1
  have v := measured (a:=a) (b:=b) (j:=3) (by omega)
  have u := measured (a:=a) (b:=b) (j:=4) (by omega)
  rw [v.1,(v.2.2.2 (by omega)).1,(v.2.2.2 (by omega)).2,u.1]
  cases a <;> cases b <;> decide

theorem control (a b : Bool) :
    command false b 1=Triplet.flip (command true b 1) 26 ∧
    command a false 3=Triplet.flip (command a true 3) 23 := by
  exact ⟨rfl,rfl⟩

theorem contact (a b : Bool) :
    path a b 44 43=a ∧ path a b 66 24=a ∧
    path a b 88 29=a ∧ path a b 88 43=b := by
  have g := (bound a b).1
  change wires (command a b 2) 43=a ∧ wires (command a b 3) 24=a ∧
    wires (command a b 4) 29=a ∧ wires (command a b 4) 43=b
  rw [snapshot a b (j:=2) (by omega),snapshot a b (j:=3) (by omega),
    snapshot a b (j:=4) (by omega),wires_seed,wires_seed,wires_seed]
  cases a <;> cases b <;> decide +kernel

theorem lands (j : Nat) (l : j=2 ∨ j=4) :
    (run initial (22*j) 24=false ∧ run initial (22*j) 43=true) ∧
    (tape (run initial (22*j))).drop 3=code := by
  have v := simulation (j:=j) (by omega)
  rw [v]
  have u := snapshot true true (j:=j) (by rcases l with rfl|rfl <;> decide)
  rw [command,ordinary] at u
  rw [u]
  change (wires (seedRow _) 24=false ∧ wires (seedRow _) 43=true) ∧ _
  rw [wires_seed]
  rcases l with rfl|rfl <;> decide +kernel

theorem reread (a b : Bool) :
    (a=true ∨ b=true → head (command a b 5)=false ∧ head (command a b 6)=true) ∧
    (a=true ∧ b=true → head (command a b 7)=false ∧ head (command a b 8)=true) := by
  have m (j : Nat) (l : j<count a b) :
      head (command a b j)=(queue a b j).headD false :=
    ((measured (Nat.le_of_lt l)).2.2.2 l).1
  constructor
  · intro e
    have p : 6<count a b := by cases a <;> cases b <;> first | decide | simp at e
    rw [m 5 (by omega),m 6 p]
    cases a <;> cases b <;> first | decide | simp at e
  rintro ⟨u,v⟩
  subst a;subst b
  rw [m 7 (by decide),m 8 (by decide)]
  decide

end Rule30.Quick.Stop.Free.Port.Tandem
