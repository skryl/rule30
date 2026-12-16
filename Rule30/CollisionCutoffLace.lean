import Rule30.CollisionCutoffGate
import Rule30.BobbinLaceEqual

/-! Linear installation of two independent input strings. Within
each pair the second packet depends on a alone. Packets three
and four depend on b alone. The pulse computes the mismatch. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Plan.Packed Ruler Weighted
open Chain (Pair)
open ForwardLoom.Bobbin (source)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin.Fifo.Lace (start same equality)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def group (p : Pair) : List Op :=
  [0,if p.1 then 0 else 1,if p.2 then minus else 2,if p.2 then 1 else minus,
   plus,2,minus,plus,2,minus,2]
def program (w : List Pair) := w.flatMap group
def mismatch (p : Pair) := (p.1 ^^ p.2).toNat
def count : List Pair → Nat
  | [] => 0
  | p::w => mismatch p+count w
def base (w : List Pair) := 2340*w.length
def input (w : List Pair) := board (base w) (program w)
def ring (w : List Pair) := 13572*w.length+192
def exhausts (w : List Pair) := ∃t,line source (start w) t=[]

theorem one (a b : Bool) :
    result 1 (group (a,b))=1 ∧ duration 1 (group (a,b))=2340+60*mismatch (a,b) ∧
    cells (group (a,b))=3586 := by decide +revert +kernel

theorem join (cs ds : List Op) (q : Q) :
    result q (cs++ds)=result (result q cs) ds ∧
    duration q (cs++ds)=duration q cs+duration (result q cs) ds ∧
    cells (cs++ds)=cells cs+cells ds := by
  induction cs generalizing q with
  | nil => simp [result,duration,cells]
  | cons c cs ih =>
    obtain ⟨a,b,e⟩ := ih (act c q)
    simp only [List.cons_append,result,duration,cells,a,b,e,Nat.add_assoc,and_self]

theorem timed (w : List Pair) :
    result 1 (program w)=1 ∧ duration 1 (program w)=base w+60*count w ∧
    cells (program w)=3586*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨a,b,e⟩ := join (group p) (program w) 1
    obtain ⟨u,v,g⟩ := one p.1 p.2
    change result 1 (group p)=1 at u
    change duration 1 (group p)=2340+60*mismatch p at v
    change cells (group p)=3586 at g
    rw [show program (p::w)=group p++program w by rfl,a,b,e,u,v,g,ih.1,ih.2.1,ih.2.2,
      count,base,base,List.length_cons]
    exact ⟨rfl,by omega,by omega⟩

theorem bound (w : List Pair) : 60*count w≤base w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons p w ih =>
    have h : mismatch p≤1 := by unfold mismatch;cases p.1 ^^ p.2 <;> decide
    unfold base at *
    rw [count,List.length_cons]
    omega

theorem empty (w : List Pair) : count w=0 ↔ exhausts w := by
  rw [exhausts,equality]
  induction w with
  | nil => exact iff_of_true rfl rfl
  | cons p w ih =>
    have h : mismatch p=0 ↔ p.1=p.2 := by
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide
    rw [count,Nat.add_eq_zero_iff,h,ih,ForwardLoom.Bobbin.Fifo.Lace.same,ForwardLoom.Bobbin.Fifo.Lace.same,List.map_cons,List.map_cons,List.cons.injEq]

theorem date (w : List Pair) : due (base w)=ring w := by
  unfold due Index.guards base ring
  omega

theorem exact (w : List Pair) (t : Nat) :
    detector.fires (run (input w) t) ↔ t=ring w ∧ exhausts w := by
  obtain ⟨a,b,_⟩ := timed w
  rw [input,Cutoff.exact a b (bound w),empty,date]

theorem stationary (w : List Pair) : detector.eventually (input w) ↔ exhausts w := by
  simp only [Detector.eventually,exact,exists_eq_left]

theorem boundaries (w : List Pair) :
    west (base w)= -759-54288*↑w.length ∧ east (base w) (program w)=148+8266*↑w.length := by
  rw [west,date,east,Index.origin,(timed w).2.2]
  unfold Index.guards base ring
  omega

end Rule30.Collision.Cutoff.Lace
