import Rule30.BobbinLogicEnergyUnit

/-! Every productive word admits a history producing exactly one 4.
There is no need to leave an uncontrolled remainder. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Branch (sec)
open Scale (route unary)
set_option Elab.async false

theorem descend (w : Tape) (k : Nat) (h : 0<mass w) (b : mass w<5^k) :
    ∃s : Tape,s.length≤36*k+35 ∧ (below w s=[4] ∨
       0<mass (below w s) ∧ mass (below w s)<mass w) := by
  obtain ⟨t,l,d⟩ := shrink w k h b
  obtain ⟨s,i,a,e,f⟩ := beforeDrop w t (Nat.ne_of_lt d)
  by_cases z : mass (sec (below w s) i)=0
  · have c : below w (s++[i+1])=unary (mass w) := by
      rw [Action.below.append,←e];exact rotate _ _ z
    by_cases g : mass w=1
    · exact ⟨s++[i+1],by simp;omega,Or.inl (c.trans (by rw [g];rfl))⟩
    obtain ⟨u,y,p⟩ := reduce (mass w) (by omega)
    exact ⟨s++[i+1]++u,by simp;omega,Or.inr (by rw [Action.below.append,c];exact p)⟩
  exact ⟨s++[i],by simp;omega,Or.inr (by
    rw [Action.below.append];exact ⟨Nat.pos_of_ne_zero z,f⟩)⟩

theorem normalize (w : Tape) (k : Nat) (h : 0<mass w) (b : mass w<5^k) :
    ∃s : Tape,s.length≤(36*k+35)*mass w ∧ below w s=[4] := by
  generalize e : mass w=m at *
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    obtain ⟨u,l,r⟩ := descend w k (by omega) (by omega)
    rcases r with r|⟨p,q⟩
    · have y := Nat.mul_le_mul_left (36*k+35) (show 1≤m from h)
      rw [Nat.mul_one] at y
      exact ⟨u,Nat.le_trans l y,r⟩
    obtain ⟨v,d,f⟩ := ih (mass (below w u)) (by omega) (below w u) rfl p (by omega)
    refine ⟨u++v,?_,by rw [Action.below.append,f]⟩
    have y := Nat.mul_le_mul_left (36*k+35) (show mass (below w u)+1≤m by omega)
    rw [Nat.mul_succ] at y
    rw [List.length_append]
    omega

theorem exactGrow (w : Tape) (k n : Nat) (h : 0<mass w) (b : mass w<5^k) :
    ∃s : Tape,s.length≤(36*k+35)*mass w+36*n ∧ below w s=unary (5^n) := by
  obtain ⟨s,l,e⟩ := normalize w k h b
  exact ⟨s++pump n,by rw [List.length_append,pump.length];omega,by
    rw [Action.below.append,e,show [4]=unary 1 by rfl,pump.leading,Nat.mul_one]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
