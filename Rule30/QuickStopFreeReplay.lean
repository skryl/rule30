import Rule30.QuickStopFreePort

/-! Replay the eastern half by ordinary bit operations. The
justification uses only the part of the orbit before the first
issued signal. The values beyond the light cone are arbitrary. -/
namespace Rule30.Quick.Stop.Free.Port

def Upper (x : Row) (n z : Nat) := ∀ i<n,x (1+↑i)=z.testBit i

def forward (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => Watched.tick ((0x7c3:Nat).testBit t) (forward z t)

def advance (z : Nat) := forward z 11
def sample (z : Nat) := (z >>> 20)%128

variable {x : Row} {n z t : Nat}

theorem Upper.step (h : Upper x (n+1) z) :
    Upper (Rule30.step x) n (Watched.tick (x 0) z) := by
  intro i u
  rw [Rule30.step]
  cases i with
  | zero =>
    rw [Watched.tick_zero,h _ (by omega)]
    have e : x (1+↑(0:Nat)+1)=z.testBit 1 := h 1 (by omega)
    rw [e]
    rfl
  | succ j =>
    rw [Watched.tick_next,show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,
      show (1:Int)+↑(j+1:Nat)+1=1+↑(j+2:Nat) by omega,
      h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Upper.read (g : Upper x n z) (l : 27≤n) : operand x=sample z := by
  apply Twenty.equal_mod (n:=7)
  intro i a
  have j : i<7 := a
  have u : (operand x).testBit i=x (21+↑i) := bit x j
  unfold operand at u
  rw [←Agree.truncate _ 7 _ j] at u
  rw [u,Nat.testBit_shiftRight,show (21:Int)+↑i=1+↑(20+i:Nat) by omega,g _ (by omega)]

private theorem column : ∀ t : Fin 11, ∀ j : Fin (layer false t.val).size,
    1≤(layer false t.val).width ∧
      ((layer false t.val).get j.val).testBit 0=(0x7c3:Nat).testBit t.val := by
  decide +kernel

theorem Primed.clock (a : Primed x) (l : t<11) :
    run x t 0=(0x7c3:Nat).testBit t := by
  have v := round a.armed (t:=t) (by rw [a.wait];exact Nat.le_of_lt l)
  rw [a.wait] at v
  obtain ⟨j,m⟩ := v.2
  obtain ⟨w,h⟩ := column ⟨t,l⟩ j
  change 1≤(layer false t).width at w
  rw [←m,←Agree.truncate _ _ 0 w,low_bit _ (by decide)] at h
  exact h

theorem Primed.replay (a : Primed x) (g : Upper x (n+11) z) :
    Upper (run x 11) n (advance z) := by
  have go (t : Nat) (l : t≤11) :
      Upper (run x t) (n+(11-t)) (forward z t) := by
    induction t with
    | zero => exact g
    | succ t ih =>
      have u := ih (by omega)
      rw [show n+(11-t)=n+(11-(t+1))+1 by omega] at u
      have v := u.step
      rw [a.clock l] at v
      exact v
  exact go 11 (by decide)

def seedRow (z : Nat) := Decade.packed (fun i => (field 0 i).1) z

theorem east (z n : Nat) : Upper (seedRow z) n z :=
  fun i _ => Decade.east _ _ i

theorem init (e : z%2^20=0xa5a8e) : Primed (seedRow z) := by
  refine ⟨Decade.west _ _,?_⟩
  have f : low (move (seedRow z))%2^21=(1+2*z)%2^21 := by
    apply Twenty.equal_mod
    intro i l
    rw [low_bit _ (by omega),move]
    cases i with
    | zero =>
      rw [show (1:Int)+↑(0:Nat)-1= -↑(0:Nat) by decide,seedRow,Decade.west,
        Nat.testBit_zero]
      change true=_
      exact Eq.symm (decide_eq_true (by omega : (1+2*z)%2=1))
    | succ j =>
      rw [show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,seedRow,Decade.east,
        Nat.testBit_succ,show (1+2*z)/2=z by omega]
  rw [f];omega

end Rule30.Quick.Stop.Free.Port
