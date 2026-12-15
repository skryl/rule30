import Rule30.QuickStopFreePath

/-! A permanently running trajectory alternates two different
seven-cell operands. Both remain one bit from a successful trial. -/
namespace Rule30.Quick.Stop.Free.Port

def Neutral := Installed (fun _ => false)

variable {x : Row} {z w : Nat}

theorem Upper.equal (h : Upper x w z) {d : Nat} (l : d≤w) (g : d≤36) :
    low x%2^d=z%2^d := by
  apply Twenty.equal_mod
  intro i e
  rw [low_bit _ (by omega),h _ (by omega)]

theorem Upper.witness (x : Row) (w : Nat) :
    ∃ z,Upper x w z ∧ z<2^w := by
  let z := Watched.pack (List.ofFn (fun i : Fin w => x (1+↑i.val)))
  refine ⟨z%2^w,?_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  intro i l
  rw [←Agree.truncate _ _ _ l]
  simp [z,Watched.pack_bit,List.getElem?_eq_getElem,l]

theorem align (t i : Nat) : ground (fun _ => false) (11*t) i=(field 0 i).1 := by
  rw [ground,terminal (n:=0) (fun _ _ => rfl) i _ (by omega)]
  unfold field
  rw [show 11*t%11=0 by omega]

theorem Neutral.returned (a : Neutral x) (k : Nat) :
    Neutral (run x (11*k)) := by
  have h := Installed.aligned a k
  have m : memory (fun _ => false) k=false := by
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [memory,ih];rfl
  rw [m] at h
  exact ⟨fun i => (h.1 i).trans ((align k i).trans (align 0 i).symm),h.2⟩

theorem Neutral.primed (a : Neutral x) : Primed x := by
  have v (i : Nat) : x (-↑i)=(field 0 i).1 := (a.1 i).trans (align 0 i)
  refine ⟨v,?_⟩
  obtain ⟨j,m⟩ := a.2
  have g : ∀ i : Fin (state false).size,(state false).get i.val%2^20=0xa5a8e := by
    decide +kernel
  have d := g j
  rw [←m] at d
  change low x%2^35%2^20=0xa5a8e at d
  have u : low (move x)%2^21=(1+2*(low x))%2^21 := by
    apply Twenty.equal_mod
    intro i h
    rw [low_bit _ (by omega),move]
    cases i with
    | zero =>
      rw [show (1:Int)+↑(0:Nat)-1= -↑(0:Nat) by decide,v,Nat.testBit_zero]
      exact Eq.symm (decide_eq_true (by omega : (1+2*low x)%2=1))
    | succ j =>
      rw [show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,Nat.testBit_succ,
        show (1+2*low x)/2=low x by omega,low_bit _ (by omega)]
  rw [u]
  omega

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem pair : ∀ j : Fin (state false).size, ∀ i : Fin 8,
    let p := (state false).get j.val + 34359738368*i.val
    (sample p=42 ∨ sample p=79) ∧ sample (advance p)=121-sample p := by
  decide +kernel

theorem Neutral.toggle (a : Neutral x) :
    (operand x=42 ∨ operand x=79) ∧ operand (run x 11)=121-operand x := by
  obtain ⟨z,v,l⟩ := Upper.witness x 38
  obtain ⟨j,m⟩ := a.2
  change low x%2^35=(state false).get j.val at m
  rw [v.equal (by decide) (by decide)] at m
  have b : z/34359738368<8 := by omega
  have g := pair j ⟨_,b⟩
  dsimp only at g
  rw [←m,show z%2^35+34359738368*(z/34359738368)=z by omega] at g
  rw [v.read (by decide),(a.primed.replay (n:=27) v).read (by decide)]
  exact g

theorem Neutral.running (a : Neutral x) :
    (∀ t,run x t 3=idle t) ∧ ∀ k,issued x k=false := by
  refine ⟨fun t => Installed.quiet a (fun _ _ => rfl),?_⟩
  intro k
  rw [issued,choice,delay]
  rcases (a.returned k).toggle.1 with e|e <;> rw [e] <;> decide

theorem seed_neutral : Neutral (seedRow seed) := by
  have g : seedRow seed=initial (fun _ => false) := by
    have h : (fun i => (field 0 i).1)=ground (fun _ => false) 0 :=
      funext (fun i => (align 0 i).symm)
    rw [seedRow,h]
    rfl
  rw [g];exact installed _

theorem alternating (k : Nat) : operand (run (seedRow seed) (11*k))=
    if k%2=0 then 42 else 79 := by
  induction k with
  | zero => exact ((east seed 27).read (by decide)).trans (by decide)
  | succ k ih =>
    rw [Nat.mul_succ,run_add,(seed_neutral.returned k).toggle.2,ih]
    split <;> split <;> omega

end Rule30.Quick.Stop.Free.Port
