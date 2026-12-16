import Rule30.TrackQuorumPursuitChange

/-! A high on every tick of an eastward run requires a long
zero interval on its first row. These intervals can fill the
characteristics skipped by the return motion. -/
namespace Rule30.TrackQuorum.Pursuit
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Rise (s : Nat → Int) (t n : Nat) :=
  ∀r : Nat,r≤n → s (t+r)=s t+r

def Reaches (s : Nat → Int) (c : Nat) (j : Int) :=
  ∃t n,c≤t ∧ Rise s t n ∧ s t≤j+t ∧ j+t≤s t+2*(n:Int)

variable {x y : Row} {s : Nat → Int} {i j : Int} {c n t : Nat}

theorem fan (h : ∀r : Nat,r≤n → run x (t+r) (i+r)=true) :
    ∀d : Nat,0<d → d≤2*n → run x t (i+d)=false := by
  induction n generalizing i t with
  | zero => intro d k l;omega
  | succ n ih =>
    have a : run x t i=true := by simpa using h 0 (by omega)
    have b := h 1 (by omega)
    rw [run,step,localRule,Int.natCast_one,Int.add_sub_cancel,a] at b
    have v : run x t (i+1)=false ∧ run x t (i+1+1)=false := by simpa using b
    have w := ih (t:=t+1) (i:=i+1) (fun r l => by
      rw [Nat.add_assoc,Nat.add_comm 1 r,Int.add_assoc,Int.add_comm 1,
        ←Int.natCast_one,←Int.natCast_add]
      exact h _ (by omega))
    intro d
    induction d using Nat.strongRecOn with
    | ind d ind =>
      intro k l
      by_cases q : d≤2
      · rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
        · exact v.1
        rw [show i+↑(2:Nat)=i+1+1 by omega];exact v.2
      have r := ind (d-2) (by omega) (by omega) (by omega)
      have e := w (d-2) (by omega) (by omega)
      rw [run,step,localRule,show i+1+↑(d-2:Nat)-1=i+↑(d-2:Nat) by omega,r,
        show i+1+↑(d-2:Nat)+1=i+↑d by omega] at e
      cases z : run x t (i+d)
      · rfl
      rw [z] at e;simp at e

theorem lit (h : Bright x s c) (a : c≤t) (w : Rise s t n) (l : s t≤j+t)
    (r : j+t≤s t+2*(n:Int)) : run x t (j+t)=decide (s t=j+t) := by
  by_cases z : s t=j+t
  · rw [decide_eq_true z,←z];exact h t a
  have v := fan (x:=x) (t:=t) (i:=s t) (n:=n) (fun u b => by
    rw [←w u b];exact h _ (by omega)) (j+t-s t).toNat (by omega) (by omega)
  rw [decide_eq_false z]
  rwa [show s t+↑(j+↑t-s t).toNat=j+↑t by omega] at v

theorem separate (r : Rightmost x y j) (g : Reaches s c j)
    (a : Bright x s c) (b : Bright y s c) : False := by
  obtain ⟨t,n,l,w,k,u⟩ := g
  exact (Ruler.front r t).1 ((lit a l w k u).trans (lit b l w k u).symm)

theorem read (p : CTS.Program) (z u v : Word)
    (cover : ∀j : Int,j≤ -4-3*(z.length:Int) → Reaches s c j)
    (a : Bright ((Queue.code p).row (z++u)) s c)
    (b : Bright ((Queue.code p).row (z++v)) s c) : u=v := by
  by_cases g : u=v
  · exact g
  obtain ⟨r,w,t,rfl,rfl,h⟩ := TrackQuorum.split g
  obtain ⟨d,l,_,f⟩ := TrackQuorum.mark p (z++r) h
  have y := TrackQuorum.bound p (3*(z++r).length+d)
  rw [List.length_append] at y
  rw [List.append_assoc,List.append_assoc] at f
  exact False.elim (separate f (cover _ (by rw [List.length_append];omega)) a b)

end Rule30.TrackQuorum.Pursuit
