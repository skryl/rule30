import Rule30.MovingReelThreadTrioLine

/-!
A late-site intervention leaves every subsequent early pin
unchanged. Matching values at separated sites do not establish
transport from one to the other.
-/
namespace Rule30.MovingReel.ThreadTrio
open ForwardLoom.Braid (view view_run)

def pin (z : Row) (n : Nat) := run z (39*n) (position n-1)
def tap (z : Row) (n : Nat) := run z (39*n+8) (position n-1)
def trial (z : Row) (n : Nat) : Row := fun j=>
  let x := run z (39*n+8)
  if j=position n-1 then !(x j) else x j

def received (z : Row) (u v : Nat) := run (trial z u) (39*(v-u)-8) (position v-1)

variable {z : Row} {s : Slot}

theorem Live.short (h : Live z s 46) (k : Nat) :
    run z (35+39*k) (position k+28)=(atSlot s k).1 := by
  have f : Live (block z k) (atSlot s k) 46 := by
    induction k with
    | zero => rw [first];exact h
    | succ n ih => rw [motion,atSlot];exact (ih.along .light).1
  have g : evolve (block z k) false 35 28=(atSlot s k).1 := (f.along .light).2.1
  rw [normal,block,view_run,view,←run_add,Nat.add_comm] at g
  exact g

theorem Live.changed (h : Live z s 53) (k : Nat) :
    run (toggle (run z 4)) (31+39*k) (position k+28)=(atSlot s k).1 := by
  have f := h.along .mark
  cases k with
  | zero =>
    have g : evolve z true 35 28=s.1 := f.2.1
    rw [show 35=5+30 by decide,later] at g
    exact g
  | succ k =>
    have u : Live (after z true) (rotate s) 46 := f.1
    have v := u.short k
    have a : atSlot (rotate s) k=atSlot s (k+1) := by
      clear v
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg rotate ih
    rw [a,after,show 39=5+34 by decide,later,view_run,view,←run_add,
      show 1+34+(35+(5+34)*k)=31+39*(k+1) by omega,
      show (-18:Int)+(position k+28)=position (k+1)+28 by unfold position;omega] at v
    exact v

theorem align (z : Row) (n : Nat) :
    toggle (run (block z (n+1)) 4)=view (trial (stage z) n) (position (n+1)-29) := by
  funext j
  rw [block,view_run]
  simp only [toggle,trial,stage,view_run,view,←run_add,
    show 39*(n+1)+4=35+(39*n+8) by omega,
    show position (n+1)-29+j=position n-1 ↔ j=46 by unfold position;omega,
    show 29+(position (n+1)-29+j)=position (n+1)+j by omega]

theorem perturb (s : Slot) {u v : Nat} (l : u<v) :
    received (ready s) u v=pin (ready s) v := by
  have f := ((startRow s).recur (u+1)).changed (v-u-1)
  have a (k : Nat) : atSlot (atSlot s (u+1)) k=atSlot s (u+1+k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg rotate ih
  rw [a,show u+1+(v-u-1)=v by omega,align,view_run,view,
    show 31+39*(v-u-1)=39*(v-u)-8 by omega,
    show position (u+1)-29+(position (v-u-1)+28)=position v-1 by unfold position;omega] at f
  rw [pin,(ports s v).1]
  exact f

def target (S j i : Nat) := S+3*j+i
def packet (f : Row → Nat → Bool) (z : Row) (j : Nat) : Slot := (f z j,f z (j+1),f z (j+2))

theorem copies (s : Slot) (j : Nat) :
    packet pin (ready s) (3*j)=s ∧ packet tap (ready s) (3*j)=s := by
  rw [packet,packet]
  unfold pin tap
  rw [(ports s (3*j)).1,(ports s (3*j+1)).1,(ports s (3*j+2)).1,
    (ports s (3*j)).2.2,(ports s (3*j+1)).2.2,(ports s (3*j+2)).2.2]
  rw [atSlot,atSlot,atSlot,triple]
  exact ⟨rfl,rfl⟩

theorem affine (s : Slot) (S j : Nat) :
    let z := ready s
    let a := atSlot s S
    packet tap z (3*j)=s ∧
    pin z (target S j 0)=a.1 ∧ pin z (target S j 1)=a.2.1 ∧ pin z (target S j 2)=a.2.2 := by
  refine ⟨(copies s j).2,?_⟩
  have h (k : Nat) : atSlot s (k+3*j)=atSlot s k := by
    induction k with
    | zero => rw [Nat.zero_add,triple];rfl
    | succ k ih => rw [Nat.succ_add,atSlot,ih];rfl
  unfold pin target
  rw [(ports s _).1,(ports s _).1,(ports s _).1]
  rw [Nat.add_zero,atSlot,atSlot,atSlot,h]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.MovingReel.ThreadTrio
