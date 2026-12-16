import Rule30.Cascade

/-! Repeat a genuine Grid pin on one input-independent path. At its
ordinary sampling times the path visits site −8. At revisits it tracks
a physical translated copy. It jumps ahead of the edge between reads.
There is a single raw high test with no stored samples. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 640

def clear (x : Row) := ∀i,8<i → x i=false

def lead (t : Nat) := 2^t.log2
def offset (t : Nat) := t-lead t
def site (t : Nat) : Int :=
  if t%3670016=3215284 then -8
  else if (offset t)%3670016=3215284 ∧ offset t+16<t.log2 then (lead t:Int)-8
  else (t:Int)+9

def original (x : Row) (t : Nat) := t%3670016=3215284 ∧ run x t (-8)=true

variable {x : Row} {p t j : Nat}

theorem before (h : clear x) (t : Nat) : run x t (t+9)=false := by
  have a := Cascade.ahead x 8 h t (-1) (by decide)
  rwa [Cascade.frame,show (8:Int)+t-(-1)=t+9 by omega] at a

theorem restore (h : clear x) (l : p+16<j) :
    run x (2^j+p) (↑(2^j:Nat)-8)=run x p (-8) := by
  have a := Cascade.prefix_period x 8 h j p (16+p) (by omega)
  rwa [Cascade.frame,Cascade.frame,show (8:Int)+↑(p+2^j:Nat)-(16+p)=↑(2^j:Nat)-8 by omega,
    show (8:Int)+p-(16+p)= -8 by omega,Nat.add_comm p] at a

theorem coprime (j : Nat) : 2^j%7=1 ∨ 2^j%7=2 ∨ 2^j%7=4 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

theorem position (l : p+16<j) :
    (2^j+p).log2=j ∧ lead (2^j+p)=2^j ∧ offset (2^j+p)=p := by
  have u := Nat.lt_two_pow_self (n:=j)
  have b : 2^j+p≠0 := by omega
  have a : (2^j+p).log2=j := by
    have := (Nat.le_log2 b).mpr (show 2^j≤2^j+p by omega)
    have := (Nat.log2_lt b).mpr (show 2^j+p<2^(j+1) by rw [Nat.pow_succ];omega)
    omega
  exact ⟨a,by rw [lead,a],by rw [offset,lead,a,Nat.add_sub_cancel_left]⟩

theorem different (u : p%3670016=3215284) (j : Nat) : (2^j+p)%3670016≠3215284 := by
  have := coprime j
  omega

theorem first (a : original x t) : run x t (site t)=true := by rw [site,if_pos a.1,a.2]

theorem repeatHit (h : clear x) (a : original x p) (l : p+16<j) :
    run x (2^j+p) (site (2^j+p))=true := by
  obtain ⟨u,v,w⟩ := position l
  rw [site,if_neg (different a.1 _),u,w,if_pos ⟨a.1,l⟩,v,restore h l,a.2]

theorem all (h : clear x) (t : Nat) :
    run x t (site t)=true ↔ original x t ∨ ∃p j,original x p ∧ p+16<j ∧ t=2^j+p := by
  constructor
  · rw [site]
    split
    · exact fun a => .inl ⟨‹_›,a⟩
    split
    · rename_i a
      intro f
      have z : t≠0 := by
        intro e
        have g := a.1
        rw [e] at g
        unfold offset at g
        omega
      have u := (Nat.le_log2 z).mp (Nat.le_refl _)
      have r : 2^t.log2+offset t=t := by rw [offset,lead,Nat.add_sub_of_le u]
      refine .inr ⟨offset t,t.log2,⟨a.1,?_⟩,a.2,r.symm⟩
      rw [←restore h a.2,r]
      exact f
    rw [before h]
    simp
  rintro (a|⟨p,j,a,l,rfl⟩)
  · exact first a
  exact repeatHit h a l

theorem late (h : clear x) (cut : Nat) :
    (∃t,cut≤t ∧ run x t (site t)=true) ↔ ∃p,original x p := by
  constructor
  · rintro ⟨t,_,u⟩
    rcases (all h t).mp u with a|⟨p,j,a,_⟩
    · exact ⟨_,a⟩
    exact ⟨_,a⟩
  rintro ⟨p,a⟩
  let j := p+cut+17
  exact ⟨2^j+p,by have := Nat.lt_two_pow_self (n:=j);unfold j at *;omega,
    repeatHit h a (by unfold j;omega)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo
