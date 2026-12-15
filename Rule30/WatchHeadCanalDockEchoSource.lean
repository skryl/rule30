import Rule30.WatchHeadCanalDockEchoClock

/-! A successful early test sees its original bit. At the first
empty slot, it sees the first symbol written by the leading one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)

def last (v : Word) : CTS.Config prog := ⟨goal.mark,v⟩
def count (s : CTS.Config prog) : Nat → Nat
  | 0 => 0
  | i+1 => (if s.tape.head?=some true ∧ prog.rules s.phase≠[] then 1 else 0)+
      count (CTS.next s) i

theorem passes (j : Nat) (v : Word) :
    let s := last (zeros (2*j)++v)
    iterateSource CTS.next s (2*j)=last v ∧ count s (2*j)=0 ∧
    ∀ i<2*j, ¬goal.marked (iterateSource CTS.next s i) := by
  induction j with
  | zero => exact ⟨rfl,rfl,fun _ h => by omega⟩
  | succ j ih =>
    intro s
    have e : s=last (false::false::(zeros (2*j)++v)) := by
      simp [s,zeros,show 2*(j+1)=2*j+1+1 by omega,List.replicate_succ]
    rw [e,show 2*(j+1)=2*j+1+1 by omega]
    have q : CTS.next (CTS.next (last (false::false::(zeros (2*j)++v))))=
        last (zeros (2*j)++v) := by simp [last,CTS.next];rfl
    refine ⟨by rw [iterateSource,iterateSource,q];exact ih.1,?_,?_⟩
    · rw [count,count,q,ih.2.1];rfl
    intro i l
    cases i with
    | zero => exact fun g => Bool.false_ne_true (Option.some.inj g.2)
    | succ i =>
      cases i with
      | zero => exact fun g => Bool.false_ne_true (Option.some.inj g.2)
      | succ i =>
        rw [iterateSource,iterateSource,q]
        exact ih.2.2 i (by omega)

theorem consume (j : Nat) (v : Word) :
    let s := CTS.initial prog (prior j++v)
    iterateSource CTS.next s (2*j+1)=last (v++[true,false]) ∧
    count s (2*j+1)=1 ∧
    ∀ i<2*j+1, ¬goal.marked (iterateSource CTS.next s i) := by
  intro s
  have q : CTS.next s=last (zeros (2*j)++(v++[true,false])) := by
    simp [s,CTS.initial,prior,CTS.next,List.append_assoc,last,prog];rfl
  obtain ⟨a,b,c⟩ := passes j (v++[true,false])
  refine ⟨by rw [iterateSource,q,a],by rw [count,q,b];rfl,?_⟩
  intro i h
  cases i with
  | zero => exact fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
  | succ i => rw [iterateSource,q];exact c i (by omega)


def onsetAt (l j : Nat) := onset l+8*costPairs j

theorem align (l j : Nat) : 2*onsetAt l j=tick l+offset j := by
  unfold tick onsetAt offset;omega

theorem duration (a d j : Nat) :
    Latch.Scan.span prog a d (zeros (2*j))=2^a*costPairs j := by
  induction j generalizing a d with
  | zero => rw [costPairs,Nat.mul_zero];rfl
  | succ j ih =>
    have z : zeros (2*(j+1))=false::false::zeros (2*j) := by
      simp [zeros,show 2*(j+1)=2*j+1+1 by omega,List.replicate_succ]
    rw [z]
    simp only [Latch.Scan.span,show ∀ i, production prog i false=[] from fun _ => rfl,
      show body []=0 by decide,List.length_nil,Nat.mul_zero,Nat.add_zero,ih]
    rw [skip,skip,Nat.pow_succ 2 a,Nat.pow_succ 2 (a+3),
      show a+3+3=a+6 by omega,Nat.pow_add 2 a 3,Nat.pow_add 2 a 6,costPairs,
      Nat.mul_add,←Nat.mul_assoc]
    simp only [if_false,Bool.false_eq_true,show 2^6=64 by decide]
    omega

theorem elapsed (l j : Nat) :
    Latch.Scan.span prog 0 (3*l) (prior j)=onsetAt l j := by
  rw [prior,Latch.Scan.span]
  simp only [show production prog 0 true=[true,false] from rfl,
    skip,if_true,show body [true,false]=38 by decide,duration]
  unfold onsetAt onset
  omega

variable {w v : Word} {j : Nat} {x : Fast.Clock}

theorem history (e : w=prior j++v) :
    let y := iterateSource CTS.next (source w) (2*j+1)
    y=last (v++[true,false]) ∧ y.phase=goal.mark ∧ y.tape.head?=some (v.head?.getD true) ∧
    count (source w) (2*j+1)=1 ∧
    ∀ i<2*j+1, ¬goal.marked (iterateSource CTS.next (source w) i) := by
  obtain ⟨a,b,c⟩ := consume j v
  dsimp only [source]
  rw [e,a]
  exact ⟨rfl,rfl,by cases v <;> rfl,b,c⟩

theorem live (p : x.Loaded prog) (f : x.E=launch 0 w) (e : w=prior j++v) :
    Age.Run prog x 0 (2*j+1) (onsetAt w.length j) := by
  have a : x.E+0=launch 0 (prior j++v) := by rw [←e,f,Nat.add_zero]
  have q := Edge.route p a
  rw [Queue.limit,←e,priorSize,Nat.zero_add,Nat.zero_add,elapsed] at q
  exact q

theorem active (p : x.Loaded prog) (f : x.E=launch 0 w) (e : w=prior j++v) :
    let y := iterateSource CTS.next (source w) (2*j+1)
    let u := onsetAt w.length j
    x.State y u ∧ (x.Mark 2 1 (x.row u) ↔ v.head?.getD true=true) ∧
      ∃ d, x.RawMove (Fast.shape prog) (x.row u) d ∧ 0<d ∧ x.State (CTS.next y) (u+d) := by
  intro y u
  have a : x.State y u := (live p f e).endState (x.start f)
  obtain ⟨g,r⟩ := x.rawTransition p a
  obtain ⟨_,z,b,_⟩ := history e
  have q : ¬CTS.halted y := by
    intro h
    change y.tape.head?=_ at b
    rw [show y.tape=[] from h] at b
    contradiction
  obtain ⟨d,h⟩ := g.mpr q
  have c : goal.marked y ↔ v.head?.getD true=true :=
    ⟨fun k => Option.some.inj (b.symm.trans k.2),fun k => ⟨z,b.trans (congrArg some k)⟩⟩
  exact ⟨a,(x.mark (p:=goal) a).symm.trans c,d,h,r d h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
