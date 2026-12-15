import Rule30.QuickStopCadenceMemoryFlight

/-! Before a break the original oscillator stays intact. The terminal branch latches permanently even under continued control pulses. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

variable {p : Program} {x : Row} {b : Bool} {n j t : Nat}

private theorem latch (a : Armed (frame p x n)) (d : hit (frame p x n)=true) :
    Latched (frame p x (n+3)) := by
  have h := pulse a d (t:=33) (by decide)
  rw [show 11*n+33=11*(n+3) by omega,start] at h
  obtain ⟨i,v⟩ := h.2
  have m : ∀ j : Fin (Free.layer true 33).size,j.val<(state true).size ∧
      (Free.layer true 33).get j.val=1+2*(state true).get j.val := by decide +kernel
  rw [(m i).2] at v
  change low (move (frame p x (n+3)))%256=1+2*_ at v
  have w := low_split (frame p x (n+3))
  have west : frame p x (n+3) 0=true := by
    cases r : frame p x (n+3) 0 <;> rw [r] at w <;> simp at w <;> first | rfl | omega
  rw [west] at w
  simp at w
  refine ⟨?_,⟨i.val,(m i).1⟩,?_⟩
  · intro k
    cases k with
    | zero => exact west
    | succ k =>
      have r := h.1 k
      rw [move,show -(k:Int)-1= -↑(k+1:Nat) by omega] at r
      exact r
  change low (frame p x (n+3))%128=(state true).get i.val
  omega

theorem latched (a : Armed (frame p x n)) (d : hit (frame p x n)=true)
    (l : n+3≤j) : Latched (frame p x j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  induction m with
  | zero => exact latch a d
  | succ m ih =>
    have w := (ih (by omega)).loop.1
    have e (i : Int) (u : i≤20) : frame p x (n+3+(m+1)) i=run (frame p x (n+3+m)) 11 i := by
      rw [←Nat.add_assoc,frame,result]
      change step _ _=step (run (frame p x (n+3+m)) 10) _
      rw [step,step,write,write,write,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    refine ⟨fun i => (e _ (by omega)).trans (w.1 i),?_⟩
    obtain ⟨i,k⟩ := w.2
    refine ⟨i,Eq.trans ?_ k⟩
    apply Twenty.equal_mod
    intro r g
    change r<7 at g
    rw [low_bit _ (by omega),low_bit _ (by omega),e _ (by omega)]

theorem transit (a : Primed (frame p x n)) (d : delay (frame p x n)=2)
    (l : t<22) : history p x (11*n+t) 3=idle t := by
  obtain ⟨i,e⟩ := (through a d (t:=t) (by omega)).2
  have u : ∀ r : Fin 22,∀ j : Fin (Port.stage 2 r.val).size,
      4≤(Port.stage 2 r.val).width ∧
      ((Port.stage 2 r.val).get j.val).testBit 3=idle r.val := by decide +kernel
  obtain ⟨w,k⟩ := u ⟨t,l⟩ i
  change 4≤(Port.stage 2 t).width at w
  rw [←e,←Agree.truncate _ _ _ (by omega),low_bit _ (by decide)] at k
  exact k

theorem signal (a : Armed (frame p x n)) (d : hit (frame p x n)=true)
    (l : t<18) : history p x (11*n+t) 3=(0x19df5:Nat).testBit t := by
  obtain ⟨i,e⟩ := (pulse a d (t:=t) (by omega)).2
  have u : ∀ r : Fin 18,∀ j : Fin (Free.layer true r.val).size,
      4≤(Free.layer true r.val).width ∧
      ((Free.layer true r.val).get j.val).testBit 3=(0x19df5:Nat).testBit r.val := by
    decide +kernel
  obtain ⟨w,k⟩ := u ⟨t,l⟩ i
  change 4≤(Free.layer true t).width at w
  rw [←e,←Agree.truncate _ _ _ (by omega),low_bit _ (by decide)] at k
  exact k

theorem isolated (a : Armed (frame p x n)) (d : hit (frame p x n)=true)
    (l : 11*n+16≤t) (r : history p x t 3=true) : history p x (t+1) 3=false := by
  have z : history p x t 2=true := by
    by_cases f : t<11*n+33
    · let s := t-11*n
      have m : 16≤s ∧ s<33 := by unfold s;omega
      have h := pulse a d (t:=s) (by omega)
      rw [show 11*n+s=t by unfold s;omega] at h
      obtain ⟨j,g⟩ := h.2
      have v : ∀ q : Fin 33,16≤q.val → ∀ k : Fin (Free.layer true q.val).size,
          let u := Free.layer true q.val
          4≤u.width ∧ ((u.get k.val).testBit 3=true → (u.get k.val).testBit 2=true) := by
        decide +kernel
      obtain ⟨w,b⟩ := v ⟨s,m.2⟩ m.1 j
      change 4≤(Free.layer true s).width at w
      rw [←g,←Agree.truncate _ _ 3 (by omega),←Agree.truncate _ _ 2 (by omega),
        low_bit _ (by decide),low_bit _ (by decide)] at b
      exact b r
    have h := (latched a d (j:=t/11) (by omega)).read (t%11)
    rw [Nat.mod_mod] at h
    rw [history] at r ⊢
    rw [h.1]
    by_cases e : t%11=1 ∨ t%11=3 ∨ t%11=8 ∨ t%11=10
    · rcases e with e|e|e|e <;> rw [e] <;> decide
    have m := h.2 (by omega)
    rw [r] at m
    exact (show ∀ q : Fin 11,true=(0x20:Nat).testBit q.val →
      (0x7af:Nat).testBit q.val=true by decide +kernel) ⟨_,by omega⟩ m
  rw [stepAt _ _ _ _ (by decide)]
  change localRule (history p x t 2) (history p x t 3) _=false
  rw [r,z]
  rfl

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
