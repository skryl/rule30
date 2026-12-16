import Rule30.ForwardLoomBobbinSwitchRun
import Rule30.CyclicScanBobbinCircuitRunout

/-! The generated slot selects any pair of continuations, including
unequal, infinite, or empty continuations. Only one input record
depends on the initial operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Switch
open HiddenTile.Ivy.Fifo (Word line)
open Release (change data)
set_option Elab.async false

def seed (n : Nat) (s t : State) (a : Bool) := page n 0 (program s t) a

theorem size (n : Nat) (s t : State) (a : Bool) :
    (seed n s t a).length≤10*Circuit.Cubic.limit n+35+5*bound s t := by
  have h := Release.sizeBound n (card (program s t) (change (n-0) false) a)
  refine Nat.le_trans h ?_
  rw [Release.size,card,List.length_append,List.length_map,show [data a,
    Release.rev (change (n-0) false) 1].length=2 from rfl]
  have := (codeSize s t).2
  omega

theorem run (n : Nat) (s t : State) (a : Bool) :
    turns (scan 0 (seed n s t a)) (n+8)=(if change n a then t else s) := by
  have h := Release.ready (renew n (program s t) a (codeSize s t).1)
  have r (u : Tape) (b : Bool) : card u false b=u++[data b,1] := by rw [card,restore];rfl
  rw [Nat.sub_self,show change 0 false=false from rfl,r,
    ←List.append_assoc [3],List.append_assoc _ _ [3,3,3,3]] at h
  have g : turns (scan 0 (seed n s t a)) n=trigger (program s t) (change n a) := h
  rw [turns.add,g,decode]

theorem branch (n m : Nat) (s t : State) (b : Bool) (h : m≤n) :
    let u := program s t
    line source (seed n s t (change m b)) (time n m u)=page n m u b ∧
    ∀w,line source w (time n m u)=page n m u b →
      ((∃k,line source w k=[]) ↔ drains (if change (n-m) b then t else s)) := by
  have e := (Release.delivery (renew n (program s t) (change m b) (codeSize s t).1) m h).2.2
  rw [Release.resume m m _ (Nat.le_refl _),Nat.sub_self,change] at e
  refine ⟨e,?_⟩
  intro w p
  have f : line source w (time n m (program s t))=
      line source (seed n s t (change m b)) (time n m (program s t)) := p.trans e.symm
  rw [Release.same f,halt,Depth.drop _ (n+8),run,Release.resume m n b h]

def install (n : Nat) (x y : Word) (a : Bool) := seed n (scan 0 x) (scan 0 y) a
def picked (n : Nat) (x y : Word) (a : Bool) := if change n a then y else x
def start (n : Nat) (x y : Word) (a : Bool) := stamp (install n x y a) (n+9)

theorem selected (n : Nat) (x y : Word) (a : Bool) :
    turns (scan 0 (install n x y a)) (n+8)=scan 0 (picked n x y a) := by
  rw [install,run,picked]
  cases change n a <;> rfl

theorem copy {w v : Word} {k : Nat} (e : turns (scan 0 w) k=scan 0 v) :
    let d := stamp w (k+1)
    phase d=phase v.length ∧ line source w d=line source v v.length := by
  have h := Release.successor w k
  rw [e] at h
  have g := Release.successor v 0
  rw [turns,stamp,stamp,Nat.zero_add] at g
  exact Prod.mk.inj (h.trans g.symm)

theorem launch (n : Nat) (x y : Word) (a : Bool) :
    let v := picked n x y a
    let d := start n x y a
    phase d=phase v.length ∧ line source (install n x y a) d=line source v v.length :=
  copy (selected n x y a)

theorem after {x y : Word} {t d : Nat}
    (h : phase t=phase d ∧ line source x t=line source y d) (k : Nat) :
    phase (t+k)=phase (d+k) ∧ line source x (t+k)=line source y (d+k) := by
  refine ⟨?_,Circuit.follows h.1 h.2 k⟩
  have f : t%5=d%5 := congrArg Fin.val h.1
  apply Fin.ext
  change (t+k)%5=(d+k)%5
  omega

theorem shifted {w v : Word} {k : Nat} (e : turns (scan 0 w) k=scan 0 v) (t : Nat) :
    let d := stamp w (k+1)
    line source w t=[] ↔ d≤t ∧ line source v (v.length+(t-d))=[] := by
  let d := stamp w (k+1)
  have a := (after (copy e) (t-d)).2
  constructor
  · intro f
    have l := Release.noEarly f (k+1)
    rw [Nat.add_sub_of_le l] at a
    exact ⟨l,a.symm.trans f⟩
  rintro ⟨l,h⟩
  rw [Nat.add_sub_of_le l] at a
  exact a.trans h

theorem continuation (n : Nat) (x y : Word) (a : Bool) (k : Nat) :
    let v := picked n x y a
    let d := start n x y a
    phase (d+k)=phase (v.length+k) ∧
      line source (install n x y a) (d+k)=line source v (v.length+k) :=
  after (launch n x y a) k

theorem exit (n : Nat) (x y : Word) (a : Bool) :
    (∃k,line source (install n x y a) k=[]) ↔ (∃k,line source (picked n x y a) k=[]) := by
  rw [halt,halt,Depth.drop _ (n+8),selected]

end Rule30.ForwardLoom.Bobbin.Fifo.Switch
