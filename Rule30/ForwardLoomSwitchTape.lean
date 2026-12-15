import Rule30.ForwardLoomSwitchGuide

/-! The initial lower row encodes only the commands. Future
operations already have preimages on that row. After each
operation the remaining tape has its original controller form. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)

abbrev Tape := List Op
def act (b : State) (o : Op) := o.act b
def front (n : Nat) (w : Tape) := n+3*w.length

def controller (n : Nat) : Tape → Row
  | [] => plate (atSite n) 0
  | o::w =>
    let a := atSite (front n w)
    let c := atSite (front n w+3)
    fuse (a-78) (guide a (controller n w) 78) (key o c (plate c 0))

def load (n : Nat) (w : Tape) (x : Row) :=
  fuse (atSite (front n w)) (controller n w) x

variable {x : Row} {n : Nat} {b : State} {w : Tape}

theorem cons (n : Nat) (w : Tape) (o : Op) : front n (o::w)=front n w+3 := by
  dsimp [front]
  omega

theorem calibrated (n : Nat) (w : Tape) : Upper (atSite (front n w)) (controller n w) := by
  intro i hi
  cases w with
  | nil => rfl
  | cons o w =>
    rw [cons] at hi ⊢
    simp only [controller,fuse,key]
    rw [if_neg (by dsimp [atSite,site] at *;omega),if_neg (by omega),if_neg (by omega)]

theorem decompose (n : Nat) (w : Tape) (o : Op) (x : Row) :
    let a := atSite (front n w)
    load n (o::w) x=fuse (a-78) (guide a (controller n w) 78)
      (key o (atSite (front n w+3)) x) := by
  rw [load,cons]
  funext i
  simp only [controller,fuse,key]
  split <;> split <;> (try split) <;> first | rfl | dsimp [atSite,site] at *;omega

theorem move (o : Op) (h : Packet x (front n (o::w)) b) :
    ∃ y, Packet y (front n w) (o.act b) ∧ run (load n (o::w) x) 78=load n w y := by
  rw [cons] at h
  have p := transit h o
  rw [decompose]
  exact ⟨_,p.1,install (calibrated n w) p.2⟩

theorem process (u : Tape) (h : Packet x (front n (u++w)) b) :
    ∃ y, Packet y (front n w) (u.foldl act b) ∧
      run (load n (u++w) x) (78*u.length)=load n w y := by
  induction u generalizing b x with
  | nil => exact ⟨x,h,rfl⟩
  | cons o u ih =>
    rw [List.cons_append] at h ⊢
    obtain ⟨y,p,e⟩ := move o h
    obtain ⟨z,q,f⟩ := ih p
    refine ⟨z,q,?_⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,e,f]

theorem finish (h : Packet x (front n w) b) :
    Packet (run (load n w x) (78*w.length)) n (w.foldl act b) := by
  have p : Packet x (front n (w++[])) b := by simpa using h
  obtain ⟨y,q,e⟩ := process w p
  rw [List.append_nil] at e
  have v : load n [] y=y := by
    funext i
    rw [load,fuse]
    split
    · rename_i hi
      exact (q.1 i hi).symm
    rfl
  rw [e,v]
  exact q

end Rule30.ForwardLoom.Switch
