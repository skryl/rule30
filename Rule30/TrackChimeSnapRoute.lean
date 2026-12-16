import Rule30.TrackChimeSnapLoad

/-! Continuous composition of identical pulse stages, one per ray.
All reports, including any later traffic after exhaustion, have a
real empty command at or before them. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line)
open Divider (Wire origin)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

theorem causal (u : Nat) (f : Wire) (t : Nat) (v : output p w u f t=true) :
    ∃m,m≤t ∧ f m=true := by
  have h (m : Nat) (a : send p w u f m=true) : Sieve.stream p w u m=true := by
    simp only [send,Sieve.Flag.expired,Bool.and_eq_true] at a
    exact a.1.1
  rw [output,Bool.or_eq_true,Divider.shifted _ _ _ _ h] at v
  rcases v with e|⟨m,g,d⟩
  · exact ⟨_,Nat.le_refl _,(Bool.and_eq_true _ _ |>.mp e).1⟩
  have l : m≤t := by
    cases d with
    | succ z r => cases z;exact Nat.le_of_lt r.1
  simp only [send,mask,Divider.choose,Bool.and_eq_true] at g
  exact ⟨_,l,g.2.1⟩

def wire : Nat → Wire
  | 0 => feed p w
  | j+1 => output p w (origin p w+j) (wire j)

def fire (j t : Nat) := ring p w (origin p w+j) (wire p w j) t
def report (j t : Nat) := t+(origin p w+j)+(Sieve.rim p w+t)
def time (i : Nat) := date p w i+seat p w i+(Sieve.rim p w+date p w i)

def Closed (j : Nat) := ∃i,line p w i=[] ∧ seat p w i<origin p w+j ∧
    ∀m,wire p w j m=true → date p w i≤m

theorem covered (j : Nat) :
    (∃i,Good p w i (wire p w j) ∧ origin p w+j≤seat p w i) ∨ Closed p w j := by
  induction j with
  | zero => exact .inl ⟨0,seeded _ _,space _ _⟩
  | succ j ih =>
    rcases ih with ⟨i,g,l⟩|⟨i,b,l,e⟩
    · by_cases h : origin p w+j=seat p w i
      · by_cases z : line p w i=[]
        · refine .inr ⟨i,z,by omega,fun m a => ?_⟩
          rw [wire] at a
          obtain ⟨r,u,f⟩ := causal p w _ _ _ a
          obtain ⟨_,k⟩ := (g.2 r).mp f
          omega
        have f := increasing p w i
        left
        refine ⟨i+1,?_,by omega⟩
        rw [wire,h]
        exact (writer g z).1
      left
      refine ⟨i,?_,by omega⟩
      rw [wire,(transparent g (Nat.lt_of_le_of_ne l h)).1]
      exact g
    refine .inr ⟨i,b,by omega,fun m a => ?_⟩
    rw [wire] at a
    obtain ⟨r,u,f⟩ := causal p w _ _ _ a
    exact Nat.le_trans (e _ f) u

theorem prior (j t : Nat) (g : fire p w j t=true) :
    ∃i,line p w i=[] ∧ time p w i≤report p w j t := by
  have v : wire p w j t=true := by
    simp only [fire,ring,Bool.and_eq_true] at g
    exact g.1.1
  unfold time report
  rcases covered p w j with ⟨i,a,l⟩|⟨i,b,l,e⟩
  · by_cases h : origin p w+j<seat p w i
    · rw [fire,(transparent a h).2] at g
      contradiction
    have y : origin p w+j=seat p w i := by omega
    by_cases b : line p w i=[]
    · obtain ⟨k,e⟩ := (a.2 t).mp v
      exact ⟨_,b,by omega⟩
    rw [fire,y,(writer a b).2] at g
    contradiction
  have := e _ v
  exact ⟨_,b,by omega⟩

def Reached (i : Nat) := ∃j,origin p w+j=seat p w i ∧ Good p w i (wire p w j)

theorem reachesEnd (i : Nat) :
    Reached p w i ∨ ∃k,Reached p w k ∧ line p w k=[] := by
  have seek (i j : Nat) (l : origin p w+j≤seat p w i) (g : Good p w i (wire p w j)) :
      Reached p w i := by
    have climb (d : Nat) (h : origin p w+j+d≤seat p w i) : Good p w i (wire p w (j+d)) := by
      induction d with
      | zero => exact g
      | succ d ih =>
        have v := ih (by omega)
        rw [←Nat.add_assoc,wire,(transparent v (by omega : origin p w+(j+d)<seat p w i)).1]
        exact v
    exact ⟨_,by omega,climb (seat p w i-(origin p w+j)) (by omega)⟩
  induction i with
  | zero => exact .inl (seek 0 0 (space p w) (seeded p w))
  | succ i ih =>
    rcases ih with v|h
    · by_cases g : line p w i=[]
      · exact .inr ⟨_,v,g⟩
      obtain ⟨j,t,e⟩ := v
      have := increasing p w i
      left
      apply seek (i+1) (j+1) (by omega)
      rw [wire,t]
      exact (writer e g).1
    exact .inr h

end Rule30.TrackChime.Snap
