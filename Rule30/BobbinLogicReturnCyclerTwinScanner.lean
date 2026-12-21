import Rule30.BobbinLogicReturnCyclerTwinRotate

/-! A state which moves right on blank, preserves that blank and
returns to itself, with a terminal transition on high. In this
benchmark one can eliminate the normalizing comparison entirely
and obtain an exact returning family. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (act below rep)
open Calls.Ages
open Turing
set_option Elab.async false

structure Scanner (k h : Nat) (f : Frame) : Prop where
  low : passage h true (adjust f k 0 k 0) (adjust f (k*k) 0 1 0)
  high : ∃g, passage h false (adjust f k 0 k 1) g

theorem scans {σ : Type} {p : Table σ} {u : Program σ} {s : σ}
    (a : passes p u) (l : p s false=some ⟨s,false,false⟩) (r : p s true=none) :
    Scanner u.radix u.period (u.layout s false) := by
  have d := a.2.2 s false
  rw [instruction,l] at d
  constructor
  · have i := d false false
    simpa only [branch,Bool.false_eq_true,if_false,l,Option.isSome_some,cell,
      Nat.mul_zero,Nat.add_zero] using i
  · have i := d false true
    simp only [branch,Bool.false_eq_true,if_false,r,Option.isSome_none,cell,
      Nat.mul_zero,Nat.add_zero,if_true] at i
    exact ⟨_,i⟩

namespace Scanner

def raw (f : Frame) (n : Nat) := word (tag f) 0 n

theorem shape (f : Frame) :
    Cut.Places (raw f) ([2]++f.front++f.middle) f.east f.last := by
  intro n
  simp only [raw,word,tag,rep,List.append_nil]

variable {k h : Nat} {f : Frame}

theorem histories (e : Scanner k h f) :
    ∃s : Tape,(4::s).length=h ∧
      (∀n, act (raw f (k*n)) (4::s)=s++[4]) ∧
      (∀n, Fold.Same (below (raw f (k*n)) (4::s)) (raw f n)) ∧
      (below (raw f 0) (4::s))≠[] ∧
      act (raw f 1) (4::s)≠s++[4] := by
  let a := adjust f k 0 k 0
  let z := board (word a 0 0)
  let s := (clock z h).tail
  obtain ⟨p,m,q,d⟩ := e.low
  have t : clock z h=4::s := p
  have l : (4::s).length=h := by rw [←t,clockLength]
  have j : (below ([2]++f.front) (4::s)).head?=some 2 := by rw [←t];exact m
  have b (n : Nat) :
      Point true (4::s) (s++[4]) (raw f (k*n)) (raw f n) := by
    have g := full.mp d 0 n
    rw [q rfl] at g
    simp only [tagWord,adjusted,Nat.mul_zero,Nat.one_mul,Nat.add_zero] at g
    rw [←t]
    exact g
  refine ⟨s,l,fun n => (b n).1,fun n => (b n).2 rfl,?_,?_⟩
  · obtain ⟨v,m⟩ := leading j 0 0
    rw [raw,m]
    simp
  · intro high
    obtain ⟨g,tg⟩ := e.high
    have other := (arrives (x:=0) (y:=0) tg (Fold.Same.refl _)).2 rfl
    simp only [adjusted,Nat.mul_zero,Nat.zero_add] at other
    change ∃v,(turns ⟨4,raw f 1⟩ h).ones=1::v at other
    have close : 4::act (raw f 1) (4::s)=(4::s)++[4] := by rw [high];rfl
    have c := Scale.closes close
    rw [l] at c
    obtain ⟨v,m⟩ := leading j 0 1
    obtain ⟨w,d⟩ := other
    rw [c] at d
    change below (word (tag f) 0 1) (4::s)=1::w at d
    rw [m] at d
    exact (show (2 : Digit)≠1 by decide) (List.cons.inj d).1

theorem exactReturn (e : Scanner k h f) :
    ∃(s : Tape) (w : Nat → Tape) (a u b : Tape), (4::s).length=h ∧ Cut.Places w a u b ∧
      (∀n,act (w (k*n)) (4::s)=s++[4]) ∧
      (∀n,below (w (k*n)) (4::s)=w n) ∧
      act (w 1) (4::s)≠s++[4] ∧ w 0≠[] := by
  obtain ⟨s,l,r,t,h0,h1⟩ := e.histories
  let w := fun n => below (raw f (k*n)) (4::s)
  have j (n) : Fold.Same (w n) (raw f n) := t n
  have a (n) : act (w n) (4::s)=act (raw f n) (4::s) := Normal.same (j n) _
  have g := (shape f).next (z:=w) r (fun _ => rfl)
  refine ⟨s,w,_,_,_,l,g,fun n => (a _).trans (r n),?_,?_,?_⟩
  · intro n
    exact sameOutput (j _) (show (4::s)=4::(4::s).tail from rfl)
  · rw [a 1]
    exact h1
  · simpa only [w,Nat.mul_zero] using h0

theorem charged (e : Scanner k h f) : Cut.Charged k h := by
  obtain ⟨s,w,a,u,b,l,g,r,t,j,d⟩ := e.exactReturn
  obtain ⟨c,v,z,_,_,a0,b0⟩ := Cut.isolate g r t j d
  have q := a0.promote b0
  rw [Action.length,l] at q
  exact q

end Scanner
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
