import Rule30.Basic

/-! Repeated exact words on one stationary column. If the gap between
starts is at most g and the window has at least 2g−1 bits, then even
variable gaps force a fixed period. Grace intervals around queue
commands can only enlarge the grace interval for that period. -/
namespace Rule30.TrackLyric.Dense
set_option Elab.async false
set_option maxHeartbeats 600000

def seen (x : Row) (i : Int) (w : Nat → Bool) (L a : Nat) :=
  ∀j,j<L → run x (a+j) i=w j

def repeats (x : Row) (i : Int) (w : Nat → Bool) (L g T : Nat) (skip : Nat → Prop) :=
  ∀s,T≤s → ¬skip s → ∃a,s≤a ∧ a<s+g ∧ seen x i w L a

variable {x : Row} {i : Int} {w : Nat → Bool} {L g T : Nat} {skip : Nat → Prop}

private theorem internal {a b : Nat} (u : seen x i w L a) (v : seen x i w L b)
    (h : a<b) (j : Nat) (l : j+(b-a)<L) : w (j+(b-a))=w j := by
  rw [←u _ l,←v _ (by omega),show a+(j+(b-a))=b+j by omega]

theorem rhythm (h : repeats x i w L g T skip) (positive : 0<g) (long : 2*g≤L+1) :
    ∃p,0<p ∧ p≤g ∧ ∀t,T+g≤t → run x (t+p) i≠run x t i →
      ∃s,s≤t+1 ∧ t<s+g ∧ skip s := by
  by_cases short : ∃a b,a<b ∧ b<a+g ∧ seen x i w L a ∧ seen x i w L b
  · obtain ⟨a,b,u,v,e,f⟩ := short
    refine ⟨b-a,by omega,by omega,fun t l ne => ?_⟩
    by_cases k : skip (t+1-g)
    · exact ⟨_,by omega,by omega,k⟩
    obtain ⟨r,lo,hi,z⟩ := h (t+1-g) (by omega) k
    have e' := (z (t-r+(b-a)) (by omega)).trans
      ((internal e f u (t-r) (by omega)).trans (z (t-r) (by omega)).symm)
    rw [show r+(t-r+(b-a))=t+(b-a) by omega,show r+(t-r)=t by omega] at e'
    exact False.elim (ne e')
  refine ⟨g,positive,Nat.le_refl _,fun t l ne => ?_⟩
  by_cases k : skip (t+1-g)
  · exact ⟨_,by omega,by omega,k⟩
  obtain ⟨r,lo,hi,z⟩ := h (t+1-g) (by omega) k
  by_cases j : skip (r+1)
  · exact ⟨_,by omega,by omega,j⟩
  obtain ⟨s,a,b,y⟩ := h (r+1) (by omega) j
  have d : ¬s<r+g := fun n => short ⟨r,s,a,n,z,y⟩
  have e := (y (t-r) (by omega)).trans (z (t-r) (by omega)).symm
  rw [show s+(t-r)=t+g by omega,show r+(t-r)=t by omega] at e
  exact False.elim (ne e)

theorem continuous (h : repeats x i w L g T (fun _ => False)) (positive : 0<g)
    (long : 2*g≤L+1) :
    ∃p,0<p ∧ p≤g ∧ ∀t,T+g≤t → run x (t+p) i=run x t i := by
  obtain ⟨p,u,v,f⟩ := rhythm h positive long
  refine ⟨p,u,v,fun t l => Classical.byContradiction fun e => ?_⟩
  obtain ⟨_,_,_,b⟩ := f t l e
  exact b

end Rule30.TrackLyric.Dense
