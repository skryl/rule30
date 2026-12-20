import Rule30.BobbinLogicReturnProcessorHalt

/-! Polynomial bounds on the expanded word, counting every digit.
No shared grammar or repetition instruction is charged as a single
symbol. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
set_option Elab.async false

def spanCost (n : Nat) := (max 1 n)^5
def factor (n : Nat) := 20000*spanCost n
def Fits (m : Nat) (f : Bool → Tape) := ∀ b, (f b).length≤m

theorem factor_pos (n : Nat) : 1≤factor n := by
  have g := Nat.pow_le_pow_left (Nat.le_max_left 1 n) 5
  rw [Nat.one_pow] at g
  unfold factor spanCost
  omega

theorem encoded (w : Tape) : (encode w).length ≤ 16*w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons d u ih =>
    have g := (show ∀d,(token d).length≤16 by decide +kernel) d
    rw [encode,List.flatMap_cons,List.length_append,←encode,List.length_cons]
    omega

theorem doubled {j n : Nat} (l : 2*max 1 j≤n) : 32*spanCost j ≤ spanCost n := by
  have p := Nat.pow_le_pow_left (Nat.le_trans l (Nat.le_max_right 1 n)) 5
  rw [Nat.mul_pow] at p
  exact p

theorem delay_cost (n : Nat) (w : Tape) {m : Nat} (a : 44≤m) (h : w.length≤m) :
    (delay n w).length ≤ 18*spanCost n*m := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases n with
    | zero =>
      rw [delay,show 18*spanCost 0=18 by decide]
      omega
    | succ n =>
      have p : left.length≤m := Nat.le_trans (by decide : left.length≤44) a
      have q : right.length≤m := Nat.le_trans (by decide : right.length≤44) a
      rw [delay,List.length_append,List.length_append]
      by_cases z : n=0
      · subst n
        rw [show 0/2=0 by rfl,delay,delay,delay,
          show 18*spanCost (0+1)=18 by decide]
        have := encoded w
        omega
      have f := ih (n/2) (by omega) left p
      have g := ih (n/2) (by omega) right q
      have e := ih (n-n/2) (by omega) w h
      have c := encoded (delay (n-n/2) w)
      have x := Nat.mul_le_mul_right m (doubled (j:=n/2) (n:=n+1) (by omega))
      have y := Nat.mul_le_mul_right m (doubled (j:=n-n/2) (n:=n+1) (by omega))
      simp only [Nat.mul_assoc] at x y f g e ⊢
      omega

variable {n m N : Nat} {w : Tape} {f : Bool → Tape}

theorem scale (N m : Nat) : m≤factor N*m := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right m (factor_pos N)

theorem compact (l : n≤N) (a : 44≤m) (h : w.length≤1012*m) :
    (delay n w).length ≤ factor N*m := by
  have g := delay_cost n w (m:=1012*m) (by omega) h
  have b : spanCost n≤spanCost N := Nat.pow_le_pow_left (by omega) _
  have z := Nat.mul_le_mul_right m b
  rw [Nat.mul_assoc,Nat.mul_left_comm (spanCost n) 1012 m] at g
  rw [factor,Nat.mul_assoc]
  omega

theorem pick_cost (l : n≤N) (a : 44≤m) (p : Fits m f) (i : Nat) :
    (pick n i f).length≤factor N*m := by
  rw [pick]
  split
  · apply compact (by omega) a
    have := readout_size f
    have := p false
    have := p true
    omega
  exact compact l a (by have := p false;omega)

theorem observe_cost (l : n≤N) (a : 44≤m) (p : Fits m f) (i : Nat) :
    (observe n i f).length≤factor N*(factor N*m) := by
  apply pick_cost l (Nat.le_trans a (scale N m))
  intro b
  exact compact (by omega) a (by have := p b; omega)

theorem ordered_cost (l : n≤N) (a : 44≤m) (p : Fits m f) (i j : Nat) :
    (ordered n i j f).length≤factor N*(factor N*(factor N*m)) := by
  apply pick_cost l (Nat.le_trans a (Nat.le_trans (scale N _) (scale N _)))
  intro b
  exact observe_cost (by omega) a (fun _ => p _) _

def pageCost (N m : Nat) := factor N*(factor N*(factor N*m))

theorem page_cost (l : n≤N) (a : 44≤m) (p : Fits m f) (i : Inst) :
    (i.page n f).length≤pageCost N m := by
  cases i with
  | const b =>
    have g := compact (w:=f b) l a (by have := p b;omega)
    exact Nat.le_trans g (Nat.le_trans (scale N _) (scale N _))
  | nand i j =>
    rw [Inst.page]
    split
    · exact Nat.le_trans (observe_cost l a (fun _ => p _) _) (scale N _)
    split <;> exact ordered_cost l a p _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
