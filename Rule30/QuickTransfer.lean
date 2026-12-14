import Rule30.QuickActivity

/-!
At a transfer, the fourth cell reaches the second cell in four ticks.
A single-site comparison at that time can supply either bit to the next
gate. Both copies retain the clock and reach further transfers.
-/
namespace Rule30.Quick

def put (x : Row) (b : Bool) : Row := fun i => if i=2 then b else x i

private def set (x : Nat) (b : Bool) := if x.testBit 1=b then x else x ^^^ 2

private theorem set_bit (x : Nat) (b : Bool) (i : Nat) :
    (set x b).testBit i = if i=1 then b else x.testBit i := by
  by_cases e : i=1
  · subst i
    cases h : x.testBit 1 <;> cases b <;> simp [set,h,Nat.testBit_xor] <;> decide
  have f : (2:Nat).testBit i=false :=
    Nat.testBit_two_pow_of_ne (n:=1) (by omega)
  simp [set,e]
  split <;> simp [f]

private theorem changed (x : Nat) (b : Bool) :
    put (state 4 x) b = state 4 (set x b) := by
  funext j
  by_cases neg : j≤0
  · rw [put,if_neg (by omega),left _ _ neg,left _ _ neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [put,right,right,set_bit]
  split <;> split <;> first | rfl | omega

private def lastFour (x : Nat) (b : Bool) : Nat → Nat
  | 0 => set (sweep x 4) b
  | n+1 => Watched.tick (clock (4+n)) (lastFour x b n)

private abbrev Good (x : Nat) (b : Bool) :=
  (sweep x 4).testBit 1=x.testBit 3 ∧
  (lastFour x b 3).testBit 0=false ∧ (lastFour x b 3).testBit 1=b ∧
  Ready (lastFour x b 4) ∧ enable (lastFour x b 4)=b ∧ (lastFour x b 2).testBit 0=true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ a : Fin 2048, Ready a.val → transfer a.val=true →
    ∀ b : Bool, Good a.val b := by decide +kernel

private theorem local_good {x : Nat} (a : Ready x) (t : transfer x=true) (b : Bool) :
    Good x b := by
  let y := x%2^11
  have e : Agree x y 11 := Agree.truncate x 11
  have eq : Agree (sweep x 4) (sweep y 4) 7 := e.sweep
  have u : Ready y := by
    unfold Ready at *
    rw [←e 1 (by decide),←e 0 (by decide),←e 2 (by decide)]
    exact a
  have v : transfer y=true := by
    unfold transfer enable augend addend at *
    rw [←e 0 (by decide),←e 2 (by decide),←e 3 (by decide),←e 4 (by decide)]
    exact t
  have h : ∀ n ≤ 4, Agree (lastFour x b n) (lastFour y b n) (7-n) := by
    intro n
    induction n with
    | zero =>
      intro _ j hj
      rw [lastFour,lastFour,set_bit,set_bit,eq _ hj]
    | succ n ih =>
      intro le
      rw [lastFour,lastFour]
      apply Agree.tick
      rw [show 7-(n+1)+1=7-n by omega]; exact ih (by omega)
  unfold Good Ready enable
  rw [eq 1 (by decide),e 3 (by decide),h 3 (by decide) 0 (by decide),
    h 3 (by decide) 1 (by decide),h 4 (by decide) 1 (by decide),
    h 4 (by decide) 0 (by decide),h 4 (by decide) 2 (by decide),
    h 2 (by decide) 0 (by decide)]
  exact check ⟨y,Nat.mod_lt _ (by decide)⟩ u v b

private theorem finish {x : Nat} (a : Ready x) (t : transfer x=true) (b : Bool)
    (n : Nat) (hn : n≤4) :
    run (put (run (row x) 4) b) n = state (4+n) (lastFour x b n) := by
  induction n with
  | zero => rw [run,a.partial _ (by decide),changed];rfl
  | succ n ih =>
    rw [run,ih (by omega),one,lastFour,←Nat.add_assoc]
    intro u
    have e : n=3 := by omega
    subst n
    exact (local_good a t b).2.1

/-- A transfer is expressed entirely at physical cells on a real row.
Only the final universal quantifier refers to the diagnostic copies. -/
def Sends (u : Row) :=
  run u 4 2 = u 4 ∧ sum.fires (run u 6) ∧
  run u 8 1 = u 4 ∧ run u 8 2 = u 4 ∧
  ∀ b : Bool,
    let v := put (run u 4) b
    sum.fires (run v 2) ∧ (gate b).fires (run v 3) ∧
    ∃ z, Ready z ∧ run v 4 = row z ∧ row z 1=b ∧ row z 2=b

theorem Ready.sends {x : Nat} (a : Ready x) (t : transfer x=true) : Sends (row x) := by
  have old : enable (Quick.next x)=x.testBit 3 := by
    rw [a.update]
    unfold transfer enable augend addend at t
    unfold nand enable operand
    generalize x.testBit 0=q at *
    generalize x.testBit 2=u at *
    generalize x.testBit 3=v at *
    generalize x.testBit 4=w at *
    cases q <;> cases u <;> cases v <;> cases w <;> simp_all
  refine ⟨?_,(a.sums 0 6 (by decide)).mpr ⟨rfl,transfer_high _ t⟩,?_,?_,?_⟩
  · rw [a.partial _ (by decide)];exact (local_good a t false).1
  · rw [a.pass];exact old
  · rw [a.pass];exact a.next.1.trans old
  intro b
  dsimp only
  obtain ⟨_,p,r,h,w,g⟩ := local_good a t b
  refine ⟨?_,?_,?_⟩
  · rw [sum_iff,finish a t _ 2 (by decide)]
    exact ⟨rfl,rfl,g⟩
  · rw [gate_iff,finish a t _ 3 (by decide)]
    exact ⟨rfl,p,r⟩
  · exact ⟨lastFour x b 4,h,finish a t b 4 (by decide),w,h.1.trans w⟩

theorem Ready.recurring {x : Nat} (a : Ready x) (n : Nat) :
    ∃ i, n ≤ i ∧ i < n+17 ∧ Sends (run (row x) (8*i)) := by
  obtain ⟨i,l,r,t,_⟩ := (a.ongoing n).1
  exact ⟨i,l,r,by rw [a.round]; exact (a.stable i).sends t⟩

/-- The finite word after supplying a bit to the second site in phase four. -/
def capture (x : Nat) (b : Bool) := set x b

theorem capture_state (x : Nat) (b : Bool) :
    put (state 4 x) b = state 4 (capture x b) := changed x b

theorem capture_bit (x : Nat) (b : Bool) (i : Nat) :
    (capture x b).testBit i = if i=1 then b else x.testBit i := set_bit x b i

theorem capture_good {x : Nat} (r : Ready x) (t : transfer x=true) (b : Bool) :
    let z := capture (sweep x 4) b
    let y := Watched.tick true (Watched.tick true (Watched.tick true z))
    y.testBit 0=false ∧ Ready (Watched.tick false y) ∧ enable (Watched.tick false y)=b := by
  obtain ⟨_,p,_,q,h,_⟩ := local_good r t b
  exact ⟨p,q,h⟩

end Rule30.Quick
