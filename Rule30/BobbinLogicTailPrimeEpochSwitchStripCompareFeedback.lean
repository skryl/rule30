import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareReturn

/-! Causal use of the computed comparison, the selected write and
the next physical test. Compare two complete orbits differing only
in the sender pin. There are no in-flight changes. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Loop

def lead (x y : Row) (i : Int) := x i≠y i ∧ agrees x y (i+1)

private theorem differs (u w b c : Bool) (h : u≠w) :
    localRule u b c≠localRule w b c := by
  cases u <;> cases w <;> cases b <;> cases c <;> simp_all [localRule]

theorem carry {x y : Row} {i : Int} (h : lead x y i) (n : Nat) :
    lead (Rule30.run x n) (Rule30.run y n) (i+↑n) := by
  induction n with
  | zero => simpa [Rule30.run] using h
  | succ n ih =>
    have g := cone h.2 (n+1)
    rw [show i+1+↑(n+1:Nat)=i+↑(n+1:Nat)+1 by omega] at g
    refine ⟨?_,g⟩
    change Rule30.step (Rule30.run x n) (i+↑(n+1:Nat))≠
      Rule30.step (Rule30.run y n) (i+↑(n+1:Nat))
    rw [Rule30.step,Rule30.step,show i+↑(n+1:Nat)-1=i+↑n by omega,
      ih.2 (i+↑(n+1:Nat)) (by omega),ih.2 (i+↑(n+1:Nat)+1) (by omega)]
    exact differs _ _ _ _ ih.1

private theorem pins {x y : Row} {i : Int} {v : Word}
    (a : channel x i (signal true v)) (b : channel y i (signal false v)) :
    lead x y i := by
  constructor
  · have g := a 0
    have h := b 0
    rw [Int.natCast_zero,Int.add_zero] at g h
    rw [g,h]
    exact (show true≠false by decide)
  intro j l
  rw [show j=i+↑((j-i-1).toNat+1:Nat) by omega,a,b]
  rfl

theorem sender (a b : Nat) (d : Bool) (v : Word) :
    lead (input a b true d v) (input a b false d v) (-48*↑a) := by
  have g (s : Bool) := approaching a b s d v 0 (Nat.zero_le _)
  simp only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.mul_zero,
    Int.add_zero,Nat.sub_zero,result,store] at g
  exact pins (g true) (g false)

theorem aligned (a b k : Nat) (d : Bool) (v : Word) (l : a≤k) :
    lead (walk (input a b true d v) k) (checkpoint (input a b false d v) a b k) 0 := by
  rw [physical (initial a b d v)]
  have h := carry (sender a b d v) (elapsed a b k)
  rw [show (-48:Int)*↑a+↑(elapsed a b k)=position a b k
    by unfold position elapsed stages distance;omega] at h
  constructor
  · simpa only [checkpoint,frame,Int.add_zero] using h.1
  intro j g
  exact h.2 (position a b k+j) (by omega)

theorem cascade {x y : Row} (h : lead x y 0) :
    p x=p y ∧ q x≠q y ∧ (write x).1≠(write y).1 ∧ (write x).2=(write y).2 ∧
      q (frame x 16 16)≠q (frame y 16 16) := by
  have t : lead (Rule30.run x 4) (Rule30.run y 4) 4 := carry h 4
  have u := carry t 5
  rw [←run_add,←run_add] at u
  have w := carry u 11
  rw [←run_add,←run_add] at w
  refine ⟨cone h.2 3 4 (by omega),t.1,u.1,u.2 10 (by decide),?_⟩
  rw [q,q,translated,translated]
  exact w.1

theorem eastward (a b k : Nat) (d : Bool) (v : Word) (l : a≤k) (r : k<b) :
    let x := walk (input a b true d v) k
    let y := checkpoint (input a b false d v) a b k
    step x=frame x 16 16 ∧ q x≠q y ∧ (write x).1≠(write y).1 ∧
      (write x).2=(write y).2 ∧ q (step x)≠q (frame y 16 16) := by
  dsimp only
  have h := (cascade (aligned a b k d v l)).2
  have g := signals (initial a b d v) k
  rw [step,g.1,g.2,decide_eq_false (Nat.not_lt.mpr l),decide_eq_true r]
  rw [g.2,decide_eq_true r] at h
  exact ⟨rfl,h⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Loop
