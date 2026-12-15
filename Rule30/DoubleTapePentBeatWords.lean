import Rule30.DoubleTapePentBeatRead

/-! A window of eleven consecutive samples recognizes the single
extra high. The same word works over every release and over the
complete terminal continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
set_option Elab.async false
set_option maxRecDepth 8192

def word (second : Bool) := if second then 2005 else 1962
def reads (second : Bool) (a : Nat → Bool) (t : Nat) :=
  ∀ i : Fin 11,a (t+i.val)=(word second).testBit i.val

def clock (e b : Bool) (q : State) (next : Bool) (t : Nat) :=
  if next=true ∧ period e≤t then (585:Nat).testBit (t-period e)
  else strip e b q next t

private def first (e b : Bool) (t : Nat) :=
  if t<delay e then (lead e b).testBit t else plain e (t-delay e)

private def final (t : Nat) :=
  if t<10 then stock t (-6-t)
  else if t<543 then seam.testBit (t-10)
  else (585:Nat).testBit (t-543)

theorem initial (e b : Bool) (i : Fin 10) :
    (lead e b).testBit i.val=(585:Nat).testBit i.val := by decide +revert +kernel

set_option maxHeartbeats 16000000 in
private theorem starts (e b s : Bool) (t : Fin 1118) (l : t.val<delay e) :
    ¬∀ i : Fin 11,first e b (t.val+i.val)=(word s).testBit i.val := by decide +revert +kernel

set_option maxHeartbeats 7000000 in
private theorem ends (s : Bool) (t : Fin 543) :
    ¬∀ i : Fin 11,final (t.val+i.val)=(word s).testBit i.val := by decide +revert +kernel

private theorem pure (e s : Bool) (t : Fin 101) :
    ¬∀ i : Fin 11,plain e (t.val+i.val)=(word s).testBit i.val := by decide +revert +kernel

private theorem near (s : Bool) (t : Fin 11) :
    (∀ i : Fin 11,pulse true 0 (125+t.val+i.val)=(word s).testBit i.val) ↔
      125+t.val=132+s.toNat := by decide +revert +kernel

theorem no_stock (e s : Bool) (t : Nat) : ¬reads s (plain e) t := by
  intro h
  apply pure e s ⟨t%101,by omega⟩
  intro i
  rw [←h i,plain,plain,stock,stock]
  apply bit.same
  dsimp only
  omega

theorem pulse_read (e s : Bool) (q : State) (t : Nat) :
    reads s (pulse e q) t ↔ e=true ∧ q=0 ∧ t=132+s.toNat := by
  by_cases g : e=true ∧ q=0 ∧ 125≤t ∧ t≤135
  · obtain ⟨rfl,rfl,l,r⟩ := g
    have h := near s ⟨t-125,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le l] at h
    simp only [reads,h,true_and]
  have b : s.toNat≤1 := by cases s <;> decide
  refine iff_of_false ?_ (fun h => g ⟨h.1,h.2.1,by omega,by omega⟩)
  intro h
  apply no_stock e s t
  intro i
  rw [←h i,pulse,if_neg (fun p => g ⟨p.1,p.2.1,by omega,by omega⟩)]

variable {e b next : Bool} {q : State} {t : Nat}

theorem beginning (l : t<delay e+10) : clock e b q next t=first e b t := by
  have h := times e
  rw [clock,if_neg (by omega),strip,first]
  split
  · rfl
  rw [if_neg (by omega),quiet _ _ _ (by omega)]

theorem ending (l : period e≤t+543) :
    clock e b q true t=final (t+543-period e) := by
  have h := times e
  rw [clock,strip,if_neg (show ¬t<delay e by omega),final]
  by_cases p : t<period e
  · rw [if_neg (by omega)]
    by_cases n : t+533<period e
    · rw [if_neg (by omega),quiet _ _ _ (by omega),if_pos (by omega),plain,stock,stock]
      apply bit.same
      unfold line
      unfold Quad.time at h
      omega
    rw [if_pos ⟨rfl,by omega⟩,if_neg (by omega),if_pos (by omega),
      show t+543-period e-10=t+533-period e by omega]
  rw [if_pos ⟨rfl,by omega⟩,if_neg (by omega),if_neg (by omega),
    show t+543-period e-543=t-period e by omega]

theorem detect (e b : Bool) (q : State) (next s : Bool) (l : t<period e) :
    reads s (clock e b q next) t ↔ e=true ∧ q=0 ∧ t=1250+s.toNat := by
  have z := times e
  have w : s.toNat≤1 := by cases s <;> decide
  by_cases low : t<delay e
  · refine iff_of_false ?_ (by omega)
    intro h
    apply starts e b s ⟨t,by omega⟩ low
    intro i
    rw [←h i,beginning (by omega)]
  by_cases nearEnd : next=true ∧ period e≤t+543
  · refine iff_of_false ?_ (by omega)
    intro h
    obtain ⟨rfl,f⟩ := nearEnd
    apply ends s ⟨t+543-period e,by omega⟩
    intro i
    rw [←h i,ending (by omega)]
    dsimp only
    rw [show t+i.val+543-period e=t+543-period e+i.val by omega]
  have a : reads s (clock e b q next) t ↔ reads s (pulse e q) (t-delay e) := by
    apply forall_congr'
    intro i
    rw [clock,if_neg (fun h => nearEnd ⟨h.1,by omega⟩),strip,if_neg (by omega),
        if_neg (fun h => nearEnd ⟨h.1,by omega⟩),
      show t+i.val-delay e=t-delay e+i.val by omega]
  rw [a,pulse_read]
  cases e
  · simp
  simp only [true_and]
  rw [show delay true=1118 by rfl] at *
  apply and_congr_right;intro _;omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
