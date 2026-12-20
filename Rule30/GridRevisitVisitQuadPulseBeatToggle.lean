import Rule30.GridRevisitVisitQuadPulseBeatInput

/-!
A single physical bit that controls an arbitrary sequence of live marker choices. Eight Q pulses restore the entire strip except that bit, which flips. The two variants emit the ordinary low and high markers independently of the exterior.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle
open Twin.Stage
open Field.Link

def word (b : Bool) : Nat := if b then 0xf67831463 else 0xf47831463
def wave (b : Bool) : Trace := digits (if b then
  "200212200020201220021201212121221200202121212000202122121212120200212212002122020200202020021221"
  else "200202012220212202020202020200202002020202122001212121212212012121201222012221200212201220122012")
def Holds (x : Tape) (n : Nat) (b : Bool) := Window x n 36 (word b).testBit
def Ready (x : Tape) (n i : Nat) (c b : Bool) := Running x n i c ∧ Holds x n b
def alt (b : Bool) (j : Nat) := b ^^ (j%2==1)

variable {x : Tape} {n i j : Nat} {c b : Bool}

theorem length (b : Bool) : (wave b).length=96 := by cases b <;> rfl

theorem marker (hn : 2≤n) (q : Holds x n b) : Running x (n+36) 0 b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 u] at q ⊢
  have f : free 34 (Range.pack (word b) 34) (Field.register b)=true := by
    cases b <;> decide +kernel
  exact ⟨rfl,⟨free_ok (Range.inside (l:=34) q) f⟩⟩

theorem raw (q : Holds x n b) : x (n+29)=b :=
  (q 29 (by decide)).trans (by cases b <;> rfl)

theorem pulse (hn : 2≤n) (q : Ready x n (8+i) c b) : Future x (n+36) (wave b) := by
  have v : examine 34 (word b) [] (Field.stack 8).reverse (wave b)=true := by
    cases b <;> decide +kernel
  rw [past_irrelevant (by decide : 4≤(Field.stack 8).reverse.length) _ _ _ (trace x n 4)] at v
  exact examine_ok hn q.2 rfl q.1.pulses.split.1.future v

theorem toggles (b : Bool) : Repeat.manyBits (Field.stack 8) (word b) % 2^36=word (!b) := by
  cases b <;> decide +kernel

theorem Ready.next (q : Ready x n (8+i) c b) : Ready (steps x 96) n i c (!b) := by
  have t : trace (steps x 96) n 96=Field.stack 8 := q.1.pulses.split.1
  refine ⟨q.1.delay,?_⟩
  intro r l
  change drop (steps x 96) n r=_
  have u := fillLocalMany (x:=drop x n) (y:=(word b).testBit) q.2 (Field.stack 8) r l
  rw [Repeat.before,t,u,Repeat.many_ok,←toggles,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem alt_zero (b : Bool) : alt b 0=b := by cases b <;> rfl

theorem alt_next (b : Bool) (j : Nat) : alt b (j+1)=(!alt b j) := by
  have e : ((j+1)%2==1)=(!(j%2==1)) := by
    apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,Bool.not_eq_true',←Bool.not_eq_true,beq_iff_eq];omega
  rw [alt,alt,e]
  cases b <;> cases (j%2==1) <;> rfl

theorem Ready.visit (q : Ready x n i c b) (l : 8*j≤i) :
    Ready (steps x (96*j)) n (i-8*j) c (alt b j) := by
  induction j with
  | zero => simpa [alt_zero]
  | succ j ih =>
    have v := ih (by omega)
    rw [show i-8*j=8+(i-8*(j+1)) by omega] at v
    rw [Nat.mul_succ,steps_add,alt_next]
    exact v.next

theorem Ready.emit (hn : 2≤n) (q : Ready x n i c b) (l : 8*j≤i) :
    steps x (96*j) (n+29)=alt b j ∧
    Running (steps x (96*j)) (n+36) 0 (alt b j) ∧
    Running (steps x (96*j)) n (i-8*j) c := by
  have v := q.visit l
  exact ⟨raw v.2,marker hn v.2,v.1⟩

theorem preserve (hn : 2≤n) {y : Tape} (h : Running x n i c)
    (e : ∀r<n,x r=y r) : Running y n i c := by
  have f : Future x n ((stack i).reverse++Field.register c) := by
    apply h.pulses.future.join
    rw [List.length_reverse,stack,train_size]
    exact h.mark.future
  obtain ⟨g,u⟩ := Live.split (Race.Guard.agree hn f e)
  rw [At,stack,train_size] at g
  rw [stack,train_size] at u
  exact ⟨g,⟨u⟩⟩

theorem Ready.reset (hn : 2≤n) (q : Ready x n i c b) (z : Bool) :
    Ready (RingScan.replace x (n+29) z) n i c z := by
  have d : ∀b z : Bool, ∀r : Fin 36,
      (if r.val=29 then z else (word b).testBit r.val)=(word z).testBit r.val := by
    decide +kernel
  refine ⟨preserve hn q.1 (fun _ l => (if_neg (by omega)).symm),?_⟩
  intro r l
  simp only [RingScan.replace,show (n+r=n+29)=(r=29) by apply propext;omega,q.2 r l]
  exact d b z ⟨r,l⟩

theorem Ready.future (hn : 2≤n) (q : Ready x n i c b) (z : Bool) (k : Nat)
    (l : 8*(j+k)≤i) :
    let y := RingScan.replace (steps x (96*j)) (n+29) z
    steps y (96*k) (n+29)=alt z k ∧
    Running (steps y (96*k)) (n+36) 0 (alt z k) ∧
    Running (steps y (96*k)) n (i-8*(j+k)) c := by
  have h := ((q.visit (j:=j) (by omega)).reset hn z).emit hn (j:=k) (by omega)
  rw [show i-8*j-8*k=i-8*(j+k) by omega] at h
  exact h

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
