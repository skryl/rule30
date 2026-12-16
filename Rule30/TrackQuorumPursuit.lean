import Rule30.TrackQuorumPair

/-! A path cannot stay on zeros in a bounded region if each
eastward move is at most one. There is no restriction on westward
moves. The obstruction is the nearest high east of a zero. -/
namespace Rule30.TrackQuorum.Pursuit
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def Slow (s : Nat → Int) (cut : Nat) := ∀u,cut≤u → s (u+1)≤s u+1

def Dark (x : Row) (s : Nat → Int) (cut : Nat) :=
  ∀u,cut≤u → run x u (s u)=false

def East (x : Row) (s : Nat → Int) (u : Nat) (j : Int) :=
  s u<j ∧ run x u j=true

variable {x : Row} {s : Nat → Int} {a j : Int} {cut u : Nat}

theorem inward (l : Slow s cut) (d : Dark x s cut) (t : cut≤u) (g : East x s u j)
    (first : ∀v,cut≤v → ∀i,i<j → ¬East x s v i) :
    s u+1=j := by
  have none (i : Int) (h : s u≤i) (k : i<j) : run x u i=false := by
    by_cases h' : s u=i
    · rw [←h'];exact d u t
    exact Bool.eq_false_iff.mpr (fun b => first u t i k ⟨by omega,b⟩)
  have a := g.1
  by_cases e : s u+1=j
  · exact e
  have k : run x (u+1) (j-1)=true := by
    rw [run,step,localRule,none _ (by omega) (by omega),Int.sub_add_cancel,g.2]
    simp
  have b : s (u+1)<j-1 := by
    have h := l u t
    by_cases r : s (u+1)=j-1
    · rw [←r,d _ (by omega)] at k;contradiction
    omega
  exact False.elim (first (u+1) (by omega) _ (by omega) ⟨b,k⟩)

theorem descend (e : Center.Edge x a) (l : Slow s cut) (d : Dark x s cut)
    (t : cut≤u) (g : East x s u j) :
    ∃v,cut≤v ∧ ∃i,i<j ∧ East x s v i := by
  apply Classical.byContradiction
  intro h
  have first : ∀v,cut≤v → ∀i,i<j → ¬East x s v i :=
    fun v b i k q => h ⟨v,b,i,k,q⟩
  have persist (m : Nat) : East x s (u+m) j := by
    induction m with
    | zero => exact g
    | succ m ih =>
      have k := inward l d (by omega) ih first
      have b : run x (u+m+1) j=true := by
        rw [run,step,localRule,show j-1=s (u+m) by omega,d _ (by omega),ih.2]
        rfl
      have a := l (u+m) (by omega)
      by_cases r : s (u+m+1)=j
      · rw [←r,d _ (by omega)] at b;contradiction
      rw [←Nat.add_assoc]
      exact ⟨by omega,b⟩
  obtain ⟨v,b,_,f⟩ := falls e j u
  have w := (persist (v+1-u)).2
  rw [Nat.add_sub_of_le (by omega),f] at w
  contradiction

theorem escape (e : Center.Edge x a) (l : Slow s cut) (d : Dark x s cut)
    (t : cut≤u) (g : East x s u j) (n : Nat) :
    ∃v,cut≤v ∧ ∃i,i≤j-n ∧ East x s v i := by
  induction n with
  | zero => exact ⟨u,t,j,by omega,g⟩
  | succ n ih =>
    obtain ⟨v,b,i,k,r⟩ := ih
    obtain ⟨w,f,z,h,q⟩ := descend e l d b r
    exact ⟨w,f,z,by omega,q⟩

theorem high (e : Center.Edge x a) (l : Slow s cut) (A B : Int)
    (lo : ∀u,cut≤u → A≤s u) (hi : ∀u,cut≤u → s u≤B) :
    ∃u,cut≤u ∧ run x u (s u)=true := by
  apply Classical.byContradiction
  intro h
  have d : Dark x s cut :=
    fun u t => Bool.eq_false_iff.mpr (fun b => h ⟨u,t,b⟩)
  obtain ⟨u,t,w⟩ := Center.later_high e (B+1) cut
  have g : East x s u (B+1) := ⟨by have := hi u t;omega,w⟩
  obtain ⟨v,b,i,k,r,q⟩ := escape e l d t g (B+1-A).toNat
  have := lo v b
  omega

theorem queue (p : CTS.Program) (w : Word) (A B : Int) (l : Slow s cut)
    (lo : ∀u,cut≤u → A≤s u) (hi : ∀u,cut≤u → s u≤B) :
    ∃u,cut≤u ∧ run ((Queue.code p).row w) u (s u)=true :=
  high (TrackQuorum.edge p w) l A B lo hi

end Rule30.TrackQuorum.Pursuit
