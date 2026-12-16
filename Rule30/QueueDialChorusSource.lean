import Rule30.QueueDialChorusLift

/-! Each input remains productive. One fixed window of command indices, independent of label values, carries only copies of the global OR. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

private theorem rotation (w : Word) (h : true∉w) : stock w++idle=idle++stock w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · change (idle++stock w)++idle=idle++(idle++stock w)
      rw [List.append_assoc,ih (by simp at h;exact h)]
    simp at h

theorem noPass {w : Word} (p : w≠[]) (h : true∉w) (i : Nat) :
    ∃v : Word,now w (4*i)=root (idle++v) ∧ stock w=idle++v := by
  cases w with
  | nil => contradiction
  | cons b w =>
    cases b
    · refine ⟨stock w,?_,rfl⟩
      induction i with
      | zero => rfl
      | succ i ih =>
        have step : Siren.after (root (idle++stock w)) 4=root (stock w++idle) := by
          simp [root,idle,Siren.after,iterateSource,CTS.next,CTS.initial,machine];decide
        rw [Nat.mul_succ,more,ih,step,rotation w (by simpa using h)]
    simp at h

theorem quiet {w : Word} (p : w≠[]) (h : true∉w) (i : Nat) :
    ¬carries (now w i).tape := by
  obtain ⟨v,e,f⟩ := noPass p h (i/4)
  have a : ∃u : Word,stock w=u++(now w i).tape := by
    rw [f,show i=4*(i/4)+i%4 by omega,more,e]
    generalize hg : i%4=k
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨[],rfl⟩
    · exact ⟨[false],rfl⟩
    · exact ⟨[false,false],rfl⟩
    · exact ⟨[false,false,false],rfl⟩
  obtain ⟨u,e⟩ := a
  rintro ⟨x,y,f⟩
  apply fresh w
  exact ⟨u++x,y,by rw [e,f,List.append_assoc,List.append_assoc,List.append_assoc]⟩

theorem trainSize (w : Word) : (train w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (token b++train w).length=_
    rw [List.length_append,List.length_cons,ih,Nat.mul_succ,Nat.add_comm (4*w.length)]
    cases b <;> rfl

theorem infinite {w : Word} (p : w≠[]) (j : Nat) : live machine (stock w) j := by
  intro i _ h
  change (now w i).tape=[] at h
  have q := quantity w
  have g : 0<w.length := List.length_pos_iff.mpr p
  have t := Nat.lt_two_pow_self (n:=i)
  have b : i<paid w i ∧ 0<(fan i w).length := by
    rw [paid,fanSize]
    by_cases z : 0<ones w
    · have := Nat.le_mul_of_pos_right (2^i) z;omega
    have := Nat.le_mul_of_pos_right (i+1) (show 0<zeros w by omega)
    omega
  have f : (now w (4*paid w i)).tape=[] := by
    rw [show 4*paid w i=i+(4*paid w i-i) by omega,more,Siren.freeze h];exact h
  rw [generation] at f
  change train (fan i w)=[] at f
  have := trainSize (fan i w)
  rw [f,List.length_nil] at this
  omega

def atBlock (w : Word) (d i : Nat) := 4*spot w.length d i

theorem addressed {w : Word} {d i : Nat} (l : i<2^d) (p : w≠[]) :
    ∃v : Word,now w (atBlock w d i)=root (token (seen w)++v) := by
  by_cases h : true∈w
  · rw [seen,decide_eq_true h];exact present l h
  obtain ⟨v,e,_⟩ := noPass p h (spot w.length d i)
  rw [seen,decide_eq_false h];exact ⟨v,e⟩

theorem marked {w : Word} (p : w≠[]) :
    (∃i,carries (now w i).tape) ↔ true∈w := by
  constructor
  · rintro ⟨i,e⟩
    exact Classical.byContradiction (fun h => quiet p h i e)
  intro h
  obtain ⟨v,e⟩ := present (by decide : 0<2^0) h
  refine ⟨4*spot w.length 0 0,[],v,?_⟩
  rw [e];rfl

theorem pair {w : Word} {d i : Nat} (l : i<2^d) (p : w≠[]) :
    ∃v : Word,(now w (atBlock w d i+1)).tape=seen w::seen w::(!seen w)::v ∧
      (now w (atBlock w d i+2)).tape=seen w::(!seen w)::(v++if seen w then mark else []) := by
  obtain ⟨v,e⟩ := addressed l p
  refine ⟨v,?_⟩
  rw [more w _ 1,more w _ 2,e]
  cases seen w <;> simp [Siren.after,iterateSource,root,token,idle,mark,CTS.initial,CTS.next,machine] <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
