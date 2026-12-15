import Rule30.CompassCaliperStation

/-!
After a stretch, the lower head moves one site right on each
ordinary tick and stops on the first one. The arriving edge
is the correct reference for the next upper-gap scan.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open Center (Edge)
open CTS (Program)
open Queue (panel body limit)
open ForwardTandem (opening)
open Pulse (Word)
open Ruler (frame)

inductive Drift : View → View → Prop
  | stop {a} : a.row a.lower=true → Drift a a
  | tick {a b} : a.row a.lower=false →
      Drift ⟨frame a.row 1,a.lower⟩ b → Drift a b

def Append (a : View) (b : Nat) (c : View) :=
  if b=0 then c=a else
    ∃ i v, Station a.row a.lower b i ∧ Drift ⟨a.row,i⟩ v ∧ Check v true c

variable {a b c : View} {m : Nat} {x : Row} {e : Int}

theorem Drift.unique (g : Drift a b) (h : Drift a c) : b=c := by
  induction g generalizing c with
  | stop y => cases h <;> simp_all
  | tick z _ ih =>
    cases h with
    | stop y => rw [y] at z;contradiction
    | tick _ y => exact ih y

theorem Append.unique (g : Append a m b) (h : Append a m c) : b=c := by
  rw [Append] at g h
  by_cases u : m=0
  · rw [if_pos u] at g h
    exact g.trans h.symm
  rw [if_neg u] at g h
  obtain ⟨_,_,k,p,d⟩ := g
  obtain ⟨_,_,r,q,z⟩ := h
  obtain rfl := k.unique r
  obtain rfl := p.unique q
  exact (d.unique z).2

theorem shift (h : Edge x e) (t : Nat) : Edge (frame x t) (e-2*↑t) := by
  have f := h.after t
  refine ⟨?_,fun _ _ => f.2 _ (by omega)⟩
  rw [frame,show e-2*↑t+↑t=e-↑t by omega]
  exact f.1

theorem glimpse (h : Edge x e) {s t : Nat} (a : s≤t) :
    frame x s (e-2*↑t)=true ↔ s=t := by
  have g := shift h s
  constructor
  · intro z
    by_cases v : s<t
    · rw [g.2 _ (by omega)] at z
      contradiction
    omega
  rintro rfl
  exact g.1

theorem drift (h : Edge x e) (t : Nat) :
    Drift ⟨x,e-2*↑t⟩ ⟨frame x t,e-2*↑t⟩ := by
  induction t generalizing x e with
  | zero =>
    simp only [Int.ofNat_zero,Int.mul_zero,Int.sub_zero,Ruler.origin]
    exact .stop h.1
  | succ n ih =>
    refine .tick (h.2 _ (by dsimp;omega)) ?_
    have z := ih (shift h 1)
    rw [show e-2*↑(n+1:Nat)=e-2*↑(1:Nat)-2*↑n by omega,
      show n+1=1+n by omega,Ruler.add]
    exact z

theorem travel (p : Program) (s n : Nat) :
    Drift ⟨(panel p).stream s,edge p (s+n)⟩ (edgeView p (s+n)) := by
  rw [edgeView,stride,show (panel p).stream (s+n)=
    frame ((panel p).stream s) (Queue.budget (Queue.data p).length n) from
      ((panel p).clock s n).symm]
  exact drift (leftmost p _) _

theorem append (p : Program) (n : Nat) {w : Word} (h : w≠[]) (v : Word) :
    Append (deck p (opening n w)) (body v) (deck p (opening n (w++v))) := by
  cases v with
  | nil => simp [Append,body]
  | cons b v =>
    have f := aim p n h (b::v)
    rw [Append,if_neg (by rw [body];omega)]
    refine ⟨_,_,f,?_,launch p (show 0<opening n (w++b::v) from
      Nat.add_pos_left (Queue.range ..).1 _)⟩
    rw [←ForwardTandem.added]
    exact travel p _ _

end Rule30.Rotor.Front.Pair.Compass.Caliper
