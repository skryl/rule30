import Rule30.PentaTwinLift
import Rule30.PentaTwinAlphabet

/-! Uniform cuts. At width h, one plain cycle rotates h of 2h
symbols. A broadcast then rotates 2h of 4h symbols, with the
last symbol supplying its bit. This restores width 4h. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program)
open Symbol
variable {α Q : Type}

def Plain (c : Controller α) (h : Nat) (u v : List α) : Prop :=
  ∃ a b k x y, a.length=h ∧ b.length=h ∧
    Scan c true false a k x ∧ Scan c false k b false y ∧ u=a++b ∧ v=y++x

def Global (c : Controller α) (h : Nat) (v w : List α) : Prop :=
  ∃ a b q k x y e, a.length=2*h ∧ b.length+1=2*h ∧
    Scan c true q a k x ∧ Scan c false k b q y ∧ c.last e=true ∧ c.ok q e=true ∧
    v=a++b++[e] ∧ w=y++c.output q e++x

theorem Plain.cycle {c : Controller α} {h : Nat} {u v : List α} (f : Plain c h u v) :
    Cycle c u v := by
  obtain ⟨_,_,_,_,_,_,_,r,s,rfl,rfl⟩ := f
  exact .plain r s

theorem Global.cycle {c : Controller α} {h : Nat} {u v : List α} (f : Global c h u v) :
    Cycle c u v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,r,s,t,j,rfl,rfl⟩ := f
  exact .global r s t j

def start (i : Code Q) (u : Lane) := stems i false u ++ [rim i false]
def finish (i : Code Q) (u : Lane) := rim i true :: stems i true u
def full (i : Code Q) (u v : Lane) := start i u ++ finish i v

def before (i : Code Q) (v : List Packet) :=
  [latch i,seed i true (.one none)] ++ seeds i true v

def after (i : Code Q) (u : List Packet) :=
  seeds i false u ++ [seed i false (.one none)]

def stage (i : Code Q) (z : Bool) (u v : List Packet) :=
  before i v ++ after i u ++ [answer i z]

def Valid (s : Two.Config Q) (h : Nat) (b : Bool) (u : Lane) : Prop :=
  u.length+1=h ∧ erase u=half s b

def Ready (p : Program Q) (s : Two.Config Q) (h : Nat) (w : Word Q) : Prop :=
  ∃ u v, Valid s h false u ∧ Valid s h true v ∧ w=full (label p s.pc) u v

theorem Ready.width {p : Program Q} {s : Two.Config Q} {h : Nat} {w : Word Q}
    (r : Ready p s h w) : w.length=2*h := by
  obtain ⟨u,v,⟨a,_⟩,⟨b,_⟩,rfl⟩ := r
  simp only [full,start,finish,stems,List.length_append,List.length_cons,
    List.length_nil,List.length_map]
  omega

theorem Ready.quiet {p : Program Q} {s : Two.Config Q} {h : Nat} {w : Word Q}
    (r : Ready p s h w) : alarm ∉ w := by
  obtain ⟨u,v,_,_,rfl⟩ := r
  simp [alarm,full,start,finish,stems]

theorem stage_alarm (p : Program Q) (s : Two.Config Q) (u v : List Packet) :
    alarm ∈ stage (label p s.pc) (flag s (p s.pc)) u v ↔ Two.stopped p s := by
  simp [alarm,stage,before,after,seeds,label_none,Two.stopped]
  unfold label
  cases p s.pc <;> simp [flag]

end Rule30.Penta.Twin
