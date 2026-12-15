import Rule30.QuickStopCadenceMemory

/-! Verify nine commands, both choices of the next eastern cell, and every ten-tick intermediate configuration of the neutral clock. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

def option (i : Fin 3) : Option Bool := if i.val=2 then none else some (i.val==1)

def judges (z : Nat) (o : Option Bool) : Bool :=
  match o with
  | none => decide (choose (sample z)=2)
  | some b => decide ((¬ ∀ i : Fin 28,z%2^35≠(state false).get i.val) ∧ sample z=(if b then 79 else 42))

def phase (z : Nat) := decide (sample (Watched.tick true z)=42)

def testWrite (z : Nat) (c : Command) :=
  judges (Watched.tick true (put c z)) (select c (phase z))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 24000000 in
private theorem check : ∀ i j : Fin 3,∀ k : Fin (Stop.layer false false 10).size,
    ∀ h : Bool,testWrite (entry 35 ((Stop.layer false false 10).get k.val) h)
      (option i,option j)=true := by
  decide +kernel

private theorem allOptions (q : Option Bool) : ∃ i, q=option i := by
  rcases q with _|⟨_|_⟩
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

variable {x : Row} {b : Bool}

private theorem before (a : Neutral x) : (Stop.layer false false 10).Holds (low (run x 10)) := by
  have h (t : Nat) (e : t≤10) :
      Ready (ground (fun _ => false) t) (Stop.layer false false t) (run x t) := by
    induction t with
    | zero => exact a
    | succ t ih =>
      have v := ih (by omega)
      rw [←reverse] at v
      rw [show schedule (fun _ => false) t=drive false t from by
        rw [schedule,Nat.mod_eq_of_lt (by omega)]] at v
      exact v.tick (Stop.checked false false ⟨t,by omega⟩)
        ((show ∀ j : Fin 10, (Stop.layer false false (j.val+1)).width≤35 by decide +kernel) ⟨t,e⟩)
  exact (h 10 (by decide)).2

theorem tested (a : Loop x b) (c : Command) :
    judges (Watched.tick true (put c (low (run x 10)))) (select c b)=true := by
  have v : Upper (run x 10) 36 (low (run x 10)) := fun _ l => (low_bit _ l).symm
  obtain ⟨k,r⟩ := before a.1
  obtain ⟨h,m⟩ := Stop.append (low (run x 10)) 35
  change low (run x 10)%2^35=_ at r
  rw [r] at m
  have valid : low (run x 10)%2^36=low (run x 10) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases e : i<36
    · simp [e]
    simp [e,low,Watched.pack_bit,List.getElem?_eq_none, Nat.le_of_not_gt e]
  rw [valid] at m
  have w := v.step
  rw [a.1.primed.clock (by decide),show (0x7c3:Nat).testBit 10=true by decide] at w
  have u := w.read (by decide)
  change operand (run x 11)=_ at u
  have p : phase (low (run x 10))=b := by
    rw [phase,←u,a.1.toggle.2,a.2]
    cases b <;> decide
  rcases c with ⟨c,d⟩
  obtain ⟨i,rfl⟩ := allOptions c
  obtain ⟨j,rfl⟩ := allOptions d
  have g := check i j k h
  rw [←m,testWrite,p] at g
  exact g

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
