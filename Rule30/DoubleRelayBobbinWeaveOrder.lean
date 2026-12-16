import Rule30.DoubleRelayBobbinWeaveReread

/-! The two raw writer samples precede both raw next-pass
samples in genuine physical time. The order holds for all
authenticated witnesses, without choosing earliest openings. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.QueueRun
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

private theorem ordered {p : CTS.Program} {c : CTS.Config p} {x : Row}
    {a b i j : Nat} (h : Queue.State c x) (u : Siren.Visit p x a i)
    (v : Siren.Visit p x b j) (l : a<b) : i<j := by
  induction a generalizing b i j c x with
  | zero =>
    have := (Siren.sound h v).1
    rw [Siren.Visit] at u
    omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Siren.Visit] at u v
      obtain ⟨r,k,e,f,rfl⟩ := u
      obtain ⟨s,m,g,t,rfl⟩ := v
      obtain ⟨_,_,_,z,_,_⟩ := Queue.command h
      have d := ((z ..).mp e).2.trans ((z ..).mp g).2.symm
      subst s
      exact Nat.add_lt_add_left (ih (Queue.guarded h e).2 f t (by omega)) _

variable {m : Machine} {w : Word} {a b i j : Nat}

theorem chronological (u : Visit m w a i) (v : Visit m w b j) (l : a<b) :
    moment m a i<moment m b j := by
  have d := ordered (Queue.ready (source m) (input w)) u v l
  apply Nat.add_lt_add_of_lt_of_le d
  apply Nat.mul_le_mul_left
  simp only [Queue.skip,Bool.false_eq_true,if_false]
  exact Nat.add_le_add
    (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

def Bit (m : Machine) (w : Word) (j : Nat) (b : Bool) (t : Nat) :=
  ∃u,Visit m w j u ∧ moment m j u=t ∧ sample m w j u=b

theorem witness {x : Word} {d : Bool} (r : Reads m w a d x) :
    ∃t,Bit m w a d t := by
  obtain ⟨v,_,u⟩ := r.1
  exact ⟨_,v,u,rfl,(r.2 v u).1⟩

theorem Bit.before {c d : Bool} (u : Bit m w a c i) (v : Bit m w b d j) (l : a<b) : i<j := by
  obtain ⟨_,g,rfl,_⟩ := u
  obtain ⟨_,h,rfl,_⟩ := v
  exact chronological g h l

theorem reread {x y : Word} {k : Nat} {d : Bool}
    (e : (m.state (false,w) (k+1)).2=x++d::y) :
    ∃a i j r s,
      let b := time m w (k+1)+8*x.length
      Bit m w a (!d) i ∧ Bit m w (a+1) d j ∧ Bit m w b (!d) r ∧ Bit m w (b+1) d s ∧
      i<j ∧ j<r ∧ r<s := by
  obtain ⟨z,_,_,l,f,g,_,p,q⟩ := feeds e
  obtain ⟨i,u⟩ := witness f
  obtain ⟨j,v⟩ := witness g
  obtain ⟨r,h⟩ := witness p
  obtain ⟨s,d⟩ := witness q
  exact ⟨writer m w k z,i,j,r,s,u,v,h,d,u.before v (Nat.lt_succ_self _),
    v.before h l,h.before d (Nat.lt_succ_self _)⟩

end Rule30.DoubleRelay.Bobbin.Weave.QueueRun
