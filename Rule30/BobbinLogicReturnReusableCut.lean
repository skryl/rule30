import Rule30.BobbinLogicReturnReusableFrame
import Rule30.BobbinLogicReturnAnchorGraph

/-! Cutting the queue just after a live register reduces the two
literal controller returns to one. The combined word has the same
length as the original pair of dormant words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable.Cut
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

variable {s t i f r c : Tape}

def sides (s t i f r : Tape) :=
  Idle f ∧ Idle r ∧ Sends (0::i) f (0::s) f ∧ Sends t r (i++[0]) r

def whole (s t c : Tape) := Idle c ∧ Sends t c (s++[0]) c

def join (f r : Tape) := r++swap f

theorem shiftFront (d : Idle f) (a : Sends (0::i) f (0::s) f) :
    Sends (i++[0]) (swap f) (s++[0]) (swap f) := by
  have zz : send 0 f=⟨0,swap f⟩ := by rw [send,d.born,Energy.install]
  have h : Sends i (swap f) s f := by
    simp only [Sends,act,below,zz,List.cons.injEq,true_and] at a
    exact a
  exact h.thenRun (Sends.row zz)

theorem combine (a : sides s t i f r) : whole s t (join f r) := by
  obtain ⟨d,e,g,h⟩ := a
  have j : Idle (swap f) := by
    intro x m
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    rcases d y l with rfl|rfl|rfl <;> decide
  exact ⟨e.append j,h.join (shiftFront d g)⟩

theorem size (f r : Tape) : (join f r).length=f.length+r.length := by
  rw [join,List.length_append,swap,List.length_map,Nat.add_comm]

theorem exists_sides (s t : Tape) (n : Nat) :
    (∃i f r,sides s t i f r ∧ f.length+r.length=n) ↔
    ∃c,whole s t c ∧ c.length=n := by
  constructor
  · rintro ⟨i,f,r,a,e⟩
    exact ⟨_,combine a,(size f r).trans e⟩
  rintro ⟨c,⟨d,g⟩,e⟩
  exact ⟨s,[],c,⟨by simp [Idle],d,Sends.empty _,g⟩,by simp [e]⟩

theorem graph :
    whole s t c ↔ Idle c ∧ Anchor.Path t c (s++[0]) := by
  rw [whole,Anchor.exact]

def start := (test++make).tail
def out := reply++make
def Returns (c : Tape) := whole start out c

def load (c : Tape) (n : Nat) : State := ⟨0,rep unit (Stack.count n)++c⟩

theorem positive (g : Returns c) (n : Nat) :
    turns (load c (n+1)) 58=load c n := by
  have a := (active .active (Stack.count n)).join g.2
  have h := Scale.closes (p:=0) (q:=0) (i:=test++make) (a:=(load c (n+1)).ones)
    (by rw [show act (load c (n+1)).ones (test++make)=start++[0] from a.1];rfl)
  rw [show below (load c (n+1)).ones (test++make)=(load c n).ones from a.2] at h
  exact h

theorem successive (g : Returns c) (j n : Nat) :
    turns (load c (n+j)) (58*j)=load c n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,show 58*(j+1)=58+58*j by omega,turns.add,positive g,ih]

theorem zero (g : Returns c) (k : Nat) :
    turns (load c 0) (2*k)=load c 0 :=
  Latch.again g.1 k

theorem nonempty (g : Returns c) : c≠[] :=
  Stack.Cycle.changes g.2 (by decide)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable.Cut
