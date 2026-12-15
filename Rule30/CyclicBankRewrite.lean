import Rule30.CyclicBankEdit

/-! The selector and presence inputs have disjoint supports. An
edit of a generated presence cell gives the complete alternative
future. An edit of the generated NAND itself changes the later
payload without altering the adjacent flag. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def payloadSites : Nat := 0xe42d497ddffd29350000000000000000000000000000000000000000000000000000

theorem inputs (a : Record) (k : Fin 272) :
    raw a k.val=(raw ⟨false,false⟩ k.val ^^
      (a.present && decide (k.val=241)) ^^ (a.high && payloadSites.testBit k.val)) := by
  cases a;decide +revert +kernel

theorem disjoint : payloadSites.testBit 241=false := by decide +kernel

def flip (s : Bank) (i : Int) : Bank :=
  fun j => if j=i then ⟨!(s j).present,(s j).high⟩ else s j

def edit (x : Row) (j : Int) : Row := fun k => if k=j then !x k else x k

theorem splice (s : Bank) (i : Int) (n p : Nat) (v : p=0 ∨ p=phase (s i).high) :
    let t := 17*n+p
    edit (run (row s) t) (pin i+↑t)=run (row (flip s i)) t := by
  have g : Stable s (flip s i) p := by
    intro j
    by_cases a : j=i
    · subst j;simp [flip,v]
    simp [flip,a]
  have h : p≤16 := by rcases v with rfl|rfl;decide;unfold phase;split <;> decide
  dsimp only
  funext j
  have z := g.changes h n j
  dsimp only at z
  rw [edit]
  split
  next e =>
    have u := z.mpr ⟨i,by simp [flip],e⟩
    exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ u
  next e =>
    apply Classical.byContradiction
    intro h
    obtain ⟨a,q,r⟩ := z.mp h
    by_cases m : a=i
    · rw [m] at r;contradiction
    simp [flip,m] at q

theorem restart (s : Bank) (i : Int) (n u : Nat) :
    let t := 17*n+phase (s i).high
    run (edit (run (row s) t) (pin i+↑t)) u=run (row (flip s i)) (t+u) := by
  dsimp only
  rw [show edit (run (row s) (17*n+phase (s i).high)) (pin i+↑(17*n+phase (s i).high))=
    run (row (flip s i)) (17*n+phase (s i).high) from splice s i n _ (Or.inr rfl),←run_add]

theorem rawIntervention (s : Bank) (i : Nat) :
    let x := run (row s) 2
    let j := 241-272*(i:Int)
    let y := edit x j
    run y (272*i) 241=((s i).present && (s i).high) ∧
      run y (272*i) 242=(s i).present := by
  let x := run (row s) 2
  let j := 241-272*(i:Int)
  have d : Rightmost (edit x j) x j :=
    ⟨by simp [edit],fun k h => by rw [edit,if_neg (by omega)]⟩
  have r := d.after (272*i)
  unfold j at r
  rw [show 241-272*(i:Int)+↑(272*i:Nat)=241 by omega] at r
  obtain ⟨_,a,b,_⟩ := port s i
  rw [show 272*i+2=2+272*i by omega,run_add] at a b
  have q : run x (272*i) 241=(!((s i).present && (s i).high)) := a
  have ne := r.1
  rw [q] at ne
  exact ⟨(show ∀ a b : Bool, a≠(!b) → a=b by decide) _ _ ne,
    (r.2 242 (by decide)).trans b⟩

end Rule30.CyclicBank
