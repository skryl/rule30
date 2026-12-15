import Rule30.CompassBellApertureSevenSource

/-!
Synchronize the unedited Rule 30 orbit and the bit-by-bit cyclic tag
run at every request, including the first accepted one. Each epoch
writes fresh clock and data tokens, with no supplied round limit.
-/
namespace Rule30.Watched.Control.Seven.Scan

variable {k m d x : Nat} {s : Line} {t : Time}

theorem later (x j : Nat) : current x (j+1)=update (current x j) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (update x)

def beginning (b : List Bool) := CTS.initial chip.program (tape b)

theorem track (b : List Bool) (j : Nat)
    (q : ∀ i<j,accept (current (value b) i)=false) :
    ∃ n s, j≤n ∧
      chip.Clear (beginning b) n
        (chip.state 0 (board (exponent b+7*j) (size b+14*j) 0 s)) ∧
      Link (exponent b+7*j) (size b+14*j) (7*j) (current (value b) j) s := by
  induction j with
  | zero =>
    refine ⟨0,startLine b,Nat.le_refl _,?_,?_⟩
    · rw [beginning,tape,←chip.initial]
      exact .nil _
    exact linked b
  | succ j ih =>
    obtain ⟨n,u,z,a,l⟩ := ih (fun i h => q i (by omega))
    obtain ⟨v,⟨r,p,g⟩,e⟩ := l.cycle (q j (by omega))
    rw [later,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc (exponent b) (7*j) 7,
      ←Nat.add_assoc (size b) (14*j) 14]
    exact ⟨n+r,v,by omega,a.add g,e⟩

theorem synchronized (b : List Bool) (j : Nat)
    (q : ∀ i<j,accept (current (value b) i)=false) :
    let x := current (value b) j
    let y := run (code.row b) (7*j)
    ∃ n s, j≤n ∧
      chip.Clear (beginning b) n
        (chip.state 0 (board (exponent b+7*j) (size b+14*j) 0 s)) ∧
      (∀ i : Nat,y (1+↑i)=bit (s (7*j+i))) ∧
      trip 0 s (7*j+13)=accept x ∧
      (if accept x then First y 21 else Gap y 7 (row (update x))) := by
  obtain ⟨n,s,u,v,l⟩ := track b j q
  obtain ⟨e,g⟩ := revisit (header b) j q
  dsimp only
  rw [encoded,g.eq]
  refine ⟨n,s,u,v,?_,?_,?_⟩
  · intro i
    rw [row,right,l.data]
  · apply Bool.eq_iff_iff.mpr
    rw [l.signal]
    simp
  cases h : accept (current (value b) j)
  · exact (miss e h).2
  exact hit e h

theorem running (b : List Bool)
    (h : ¬alarm.eventually (code.row b)) (n : Nat) :
    ¬CTS.halted (iterateSource CTS.next (beginning b) n) := by
  have q (i : Nat) : accept (current (value b) i)=false :=
    Bool.eq_false_iff.mpr (fun u => h ((every b).mpr ⟨i,u⟩))
  obtain ⟨r,s,l,a,g⟩ := track b n (fun i _ => q i)
  intro empty
  have after (j : Nat) : CTS.halted (iterateSource CTS.next (beginning b) (n+j)) := by
    induction j with
    | zero => exact empty
    | succ j ih =>
      have e (i : Nat) (c : CTS.Config chip.program) :
          iterateSource CTS.next c (i+1)=CTS.next (iterateSource CTS.next c i) := by
        induction i generalizing c with
        | zero => rfl
        | succ i ih => exact ih (CTS.next c)
      rw [←Nat.add_assoc,e]
      unfold CTS.halted at ih ⊢
      rw [CTS.next,ih]
      exact ih
  have z := after (r-n)
  rw [Nat.add_sub_of_le l] at z
  have u := a.arrive 0
  rw [Nat.add_zero] at u
  rw [u] at z
  change chip.encode (board (exponent b+7*n) (size b+14*n) 0 s) = [] at z
  simp [board,first,Tag.Table.encode,Tag.Table.token] at z

def exampleBits := List.ofFn (fun i : Fin 19 => (518777 : Nat).testBit i.val)

theorem marked_example :
    target.prog.size=3384 ∧ target.mark.val=4 ∧
    Halts CTS.next target.marked (CTS.initial target.prog (tape exampleBits)) ∧
    requests 527 (value exampleBits)=298 ∧ First (code.row exampleBits) 3710 := by
  have h : value exampleBits=226+2048*518777 := by decide +kernel
  have a : First (code.row exampleBits) 3710 := by rw [encoded,h];exact sample.2
  exact ⟨chip_size,by decide +kernel,(alarm_iff _).mp ⟨_,a.1⟩,by rw [h];exact sample.1,a⟩

theorem varying :
    ∃ i j : Fin target.prog.size,i ≠ target.mark ∧ j ≠ target.mark ∧
      (target.prog.rules i).length%target.prog.size ≠
        (target.prog.rules j).length%target.prog.size ∧
      (target.prog.rules i).count true%target.prog.size ≠
        (target.prog.rules j).count true%target.prog.size := by
  refine ⟨⟨1692, by decide +kernel⟩,⟨1698, by decide +kernel⟩,?_⟩
  decide +kernel

end Rule30.Watched.Control.Seven.Scan
