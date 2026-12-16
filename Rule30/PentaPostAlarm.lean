import Rule30.PentaPostFollow

/-! A fixed-site causal decision rule. It runs at every laboratory
time. The old samples determine both whether a reading is due and
its polarity. Only then is the current bit used. -/
namespace Rule30.Penta.Post
set_option Elab.async false
variable (c p : CTS.Program) (w : List Bool)

def appointment (n : Nat) := distance c w (3*n+1)

theorem above (n : Nat) : n<appointment c w n := by
  have bound (r : Nat) : r≤distance c w r := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih => exact Nat.lt_of_le_of_lt ih (earlier c w (Nat.lt_succ_self _))
  have g := bound (3*n+1)
  unfold appointment
  omega

theorem rises {i j : Nat} (e : i<j) : appointment c w i<appointment c w j :=
  earlier c w (by omega)

def guess (q : Signal) (d n : Nat) : Option Bool :=
  let v := load c q d
  if appointment c v n = d then some (sign c p v (clip q d) n) else none

def mismatch (b : Bool) : Option Bool → Bool
  | none => false
  | some k => b ^^ k

def vote (q : Signal) (d n : Nat) := mismatch (q d) (guess c p q d n)
def fire (clock : Nat → Nat) (q : Signal) (d : Nat) :=
  (List.range d).any fun j => vote c p q d (clock j)

theorem predetermined {q q' : Signal} {d : Nat} (a : ∀i<d,q i=q' i) (n : Nat) :
    guess c p q d n = guess c p q' d n := by
  rw [guess,guess,load,load,clipped a]

theorem opened {d n : Nat}
    (h : appointment c (load c (trace (seed c w)) d) n=d) :
    shift c w<d := by
  have f := late c (load c (trace (seed c w)) d) (3*n+1)
  rw [←offset_eq,size] at f
  rw [←offset_eq]
  unfold appointment at h
  unfold offset at *
  omega

theorem decided (d n : Nat) :
    guess c p (trace (seed c w)) d n =
      if appointment c w n=d then some (sign c p w (trace (seed c w)) n) else none := by
  rw [guess]
  by_cases g : shift c w<d
  · rw [loaded c w g]
    split
    · rename_i e
      exact congrArg some (sign_before c p w (fun _ l => prior _ l) (Nat.le_of_eq e))
    rfl
  have y : appointment c w n≠d := fun e => g (e ▸ late c w (3*n+1))
  rw [if_neg y,if_neg (fun e => g (opened c w e))]

theorem voting (d n : Nat) :
    vote c p (trace (seed c w)) d n=true ↔
      appointment c w n=d ∧ Observer.bit c p w n=true := by
  rw [vote,decided]
  by_cases a : appointment c w n=d
  · rw [if_pos a,mismatch,←a,appointment,transmitted]
    simp
  rw [if_neg a]
  simp [mismatch,a]

theorem event (clock : Nat → Nat) (l : ∀ j, j≤clock j) (d : Nat) :
    fire c p clock (trace (seed c w)) d=true ↔
      ∃j, appointment c w (clock j)=d ∧ Observer.bit c p w (clock j)=true := by
  rw [fire,List.any_eq_true]
  constructor
  · rintro ⟨j,_,a⟩
    exact ⟨j,(voting c p w d _).mp a⟩
  rintro ⟨j,e,f⟩
  have b := Nat.lt_of_le_of_lt (l j) (above c w (clock j))
  rw [e] at b
  exact ⟨j,List.mem_range.mpr b,(voting c p w d _).mpr ⟨e,f⟩⟩

end Rule30.Penta.Post
