import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadWord

/-! The seven branches are ordinary shifted local Rule 30 kernels.
Only the first eight data bits select a branch. -/
namespace Rule30.WriteChain.Strip.Head

def instruction (v : Word) := code (pack v)

def bare (v : Word) : Row := fun j => if j<0 then false else atBit v j.toNat

theorem eight {v w : Word} (h : ∀i,i<8 → atBit v i=atBit w i) :
    instruction v=instruction w := by
  simp only [instruction,code,Test,select,pack,atBit,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

theorem offset (w : Word) : (code w).1≤2*(code w).2+2 := by
  unfold code
  cases Test w <;> cases atBit w 4 <;> cases atBit w 5 <;> cases select w <;> decide

theorem bit_drop (w : Word) (d j : Nat) : atBit (w.drop d) j=atBit w (d+j) := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    cases w with
    | nil => simp [atBit]
    | cons x w => rw [Nat.succ_add];exact ih w

theorem cone (v : Word) (d j : Nat) (l : d≤j) :
    atBit (forward (pack v) d) j=run (bare v) d (↑j-2) := by
  induction d generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [forward,run,bare,if_neg (by omega),show (↑(j+1+1:Nat)-2:Int).toNat=j by omega]
        rfl
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [forward,atRaw,atBit,run,step,ih j (by omega),ih (j+1) (by omega),
        ih (j+1+1) (by omega),show (↑(j+1:Nat):Int)-2-1=↑j-2 by omega,
        show (↑(j+1:Nat):Int)-2+1=↑(j+1+1:Nat)-2 by omega]

theorem shifted (v : Word) (j : Nat) :
    let i := instruction v
    atBit (rewrite v) j=run (bare v) i.1 (↑j+2*↑i.2) := by
  have h := offset (pack v)
  dsimp only
  rw [rewrite,next,bit_drop,bit_drop,cone _ _ _ (by omega),instruction]
  congr 1
  omega

theorem width (v : Word) :
    (rewrite v).length+2*(instruction v).2=v.length+(instruction v).1 := by
  have h := size (format v)
  rw [←packed] at h
  simp only [pack,List.length_cons] at h
  rw [instruction,pack]
  omega

theorem remote (v w : Word) {j : Nat} (h : ∀i,i<8 → atBit v i=atBit w i)
    (g : ∀i,j≤i+2 → i≤j+12 → atBit v i=atBit w i) :
    atBit (rewrite v) j=atBit (rewrite w) j := by
  have e := eight h
  rw [shifted,shifted,e]
  have b := duration (pack w)
  have p := offset (pack w)
  rw [instruction]
  generalize (code (pack w)).2=r at b p ⊢
  generalize (code (pack w)).1=d at b p ⊢
  suffices a : ∀t : Nat,∀i : Int,(↑j:Int)-2+↑t≤i → i+↑t≤↑j+12 →
      run (bare v) t i=run (bare w) t i from a d _ (by omega) (by omega)
  intro t
  induction t with
  | zero =>
    intro i l u
    rw [run,run,bare,bare]
    by_cases q : i<0
    · rw [if_pos q,if_pos q]
    rw [if_neg q,if_neg q]
    exact g _ (by omega) (by omega)
  | succ t ih =>
    intro i l u
    rw [run,run,step,step,ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]

end Rule30.WriteChain.Strip.Head
