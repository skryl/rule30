import Rule30.MotorProgramTable

/-! Read a single lane of the certificate on the actual infinite row. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program

structure Certificate (j : Input) : Prop where
  returns : rounds (stamp j) 18=true
  early : portion (after (stamp j) 35) 85 1=paint (target j) 1 0 1
  bits : portion (reset j) 77 3=paint (target j) 4 3 3
  failure : portion (moveWord (reset j)) 54 8=solid 133 8
  passes : quiet (reset j) 12=true
  low48 : portion (frontier (reset j)) 0 7=paint (target j) 44 102 7
  low49 : portion (terminal (reset j)) 0 7=paint (target j) 83 86 7
  column : samples (cone (terminal (reset j))) 308=paint (target j) highTrace lowTrace 309
  diagnostic : quiet (edited (reset j)) 12=true
  escaped : portion (frontier (edited (reset j))) 0 7=solid 102 7

theorem certificate (j : Input) : Certificate j := by
  have e := checked j
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,h⟩,i⟩,k⟩,l⟩ := e
  exact ⟨a,b,c,d,f,g,h,i,k,l⟩

variable {m : Mask} {n z x w k u : Nat} {j : Input}

/-- The symbol check is sufficient because reload is an equivalence on
arbitrary payloads. No previous record needs to be supplied at a reset. -/
theorem rolling (h : Fits m (367+24*k) z (load x)) (e : rounds z k=true) :
    runs x k ∧ Fits m 367 (after z (2*k)) (load (state x k)) ∧
    ∀ i<k, symbol (middle (state x i))=byte (k-1-i) := by
  induction k generalizing x z with
  | zero => exact ⟨by intro i hi;omega,h,by intro i hi;omega⟩
  | succ k ih =>
    rw [rounds,Bool.and_eq_true,beq_iff_eq] at e
    have mid : Fits m (367+24*k+12) (moveWord z) (middle x) :=
      (h.trim (k:=367+24*k+12+12) (by omega)).advance
    have sym : symbol (middle x)=byte k := by
      have bound : byte k < 2^8 := by unfold byte;split <;> decide
      have b := mid.uniform (by omega) e.1
      rw [Nat.mod_eq_of_lt bound,Nat.shiftRight_eq_div_pow] at b
      exact b
    have en : enabled x=true := by
      rw [enabled,sym]
      unfold byte
      split <;> decide
    have more := mid.advance
    rw [(reload x).mpr en] at more
    obtain ⟨r,a,b⟩ := ih more e.2
    rw [Nat.mul_succ,show 2*k+2=(2*k+1)+1 by omega,after,after,
      show state x (k+1)=state (payload x) k by rfl]
    refine ⟨?_,a,?_⟩
    · rintro (_|i) hi
      · exact en
      · exact r i (by omega)
    · rintro (_|i) hi
      · rw [show k+1-1-0=k by omega]
        exact sym
      · rw [show k+1-1-(i+1)=k-1-i by omega]
        exact b i (by omega)

def saved (m : Mask) (j : Input) (u : Nat) := state (input m j u) 18

theorem stored (m : Mask) (j : Input) (u : Nat) :
    Fits m 367 (reset j) (load (saved m j u)) :=
  (rolling (k:=18) (initial m j u) (certificate j).returns).2.1

theorem runs18 (m : Mask) (j : Input) (u : Nat) :
    runs (input m j u) 18 :=
  (rolling (k:=18) (initial m j u) (certificate j).returns).1

theorem at396 (m : Mask) (j : Input) (u : Nat) :
    run (launch m j u) 396=start 55 (saved m j u) :=
  (orbit (j:=19) (by decide) (runs18 m j u)).1

/-- Eighteen consecutive complete resets, with the same sequence of
intermediate bytes for every program and operand. The next reset fails. -/
theorem resets (m : Mask) (j : Input) (u : Nat) :
    let x := input m j u
    (∀ i<18, symbol (middle (state x i))=if i=0 ∨ i=7 then 5 else 53) ∧
    (∀ i≤18, run (launch m j u) (22*i)=start (19+2*↑i) (state x i)) ∧
    reverseSteps 18 (saved m j u)=x ∧
    ¬∃ y, run (launch m j u) 418=start 57 y := by
  obtain ⟨r,_,bytes⟩ := rolling (k:=18) (initial m j u) (certificate j).returns
  dsimp only
  refine ⟨?_,?_,recovered _ _,?_⟩
  · intro i hi
    rw [bytes i hi,byte]
    split <;> split <;> first | rfl | omega
  · intro i hi
    exact (orbit (j:=19) (k:=i) (by decide) (fun t ht => r t (by omega))).1
  · have h := ((stored m j u).trim (k:=355+12) (by decide)).advance
    have e : symbol (middle (saved m j u))=133 := by
      have z := h.uniform (by decide) (certificate j).failure
      rw [Nat.shiftRight_eq_div_pow] at z
      exact z
    rw [show (418:Nat)=396+22 by decide,run_add,at396]
    change ¬∃ y, run _ 22=start (55+2) y
    rw [cycle_iff,enabled,e]
    decide

theorem Fits.travel (h : Fits m (n+12*k) z w) :
    Fits m n (after z k) (word w k) := by
  induction k generalizing z w with
  | zero => exact h
  | succ k ih => exact ih ((h.trim (k:=n+12*k+12) (by omega)).advance)

/-- The first copy at 385 and the three-cell code at the full reset. -/
theorem output (m : Mask) (j : Input) (u : Nat) :
    let a := answer m j
    let y := run (launch m j u) 396
    run (launch m j u) 385 169=a ∧ y 162=(!a) ∧ y 163=(!a) ∧ y 164=a := by
  have h := certificate j
  have p := Fits.travel (k:=35) (n:=379) (initial m j u)
  have b := p.block (by decide) h.early
  rw [target_bit] at b
  have q := (stored m j u).block (by decide) h.bits
  rw [target_bit] at q
  have live35 : live (load (input m j u)) 35 :=
    fun i hi => (schedule (runs18 m j u)).2 i (by omega)
  have step35 := ((prepared 19 _).passes (by decide) live35).1
  have early := step35.data 85
  have data (i : Nat) := (prepared 55 (load (saved m j u))).data (77+i)
  have read (i : Nat) (lt : i<3) :
      run (launch m j u) 396 (162+↑i)=(if answer m j then 4 else 3 : Nat).testBit i := by
    have e := mod_bits q lt
    rw [Nat.testBit_shiftRight] at e
    rw [at396,start,show (162:Int)+↑i=55+30+↑(77+i:Nat) by omega,data,e]
  have a := mod_bits b (show 0<1 by decide)
  rw [Nat.testBit_shiftRight,Nat.add_zero] at a
  dsimp only
  refine ⟨early.trans (a.trans ?_), (read 0 (by decide)).trans ?_,
    (read 1 (by decide)).trans ?_, (read 2 (by decide)).trans ?_⟩ <;>
    cases answer m j <;> decide

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
