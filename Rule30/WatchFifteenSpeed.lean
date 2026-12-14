import Rule30.WatchFifteenSites

/-!
Flipping bit 3 in the seventh phase switches to a faster family.
It consumes one block every 36 ticks instead of averaging 63.
The altered speed continues for arbitrarily many blocks.
-/
namespace Rule30.Watched.Control.Fifteen

open Store
open Twelve.Quarter (Prefix)

namespace Short

private def next (cap : Nat) (p : Prefix) (c : Bool) : Prefix :=
  let n := p.width
  let s := Banks.expand n c p.data
  if s.length≤cap then ⟨n,s⟩
  else ⟨n-1,Banks.compact (s.map (· % 2^(n-1)))⟩

private theorem include_next {p : Prefix} {x : Nat} (h : p.has x) (c : Bool) (cap : Nat) :
    (next cap p c).has (tick c x) := by
  have a := Banks.expanded (n:=p.width) (s:=p.data) h c
  simp only [next]
  split
  · exact a
  apply Banks.covered
  apply List.mem_map.mpr
  refine ⟨_,a,?_⟩
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.sub_le _ _))

def check (cap m : Nat) (test : Nat → Bool) : List Bool → Prefix → Bool
  | [],p => decide (m≤p.width) && p.data.all (fun z => test (z%2^m))
  | c::cs,p => decide (0<p.width) && (c || p.data.all (fun i => !i.testBit 0)) &&
      check cap m test cs (next cap p c)

theorem sound {p : Prefix} {x cap m : Nat} {test : Nat → Bool} (bits : List Bool)
    (h : p.has x) (a : check cap m test bits p=true) :
    Twelve.allowed bits x=true ∧ test (feed bits x%2^m)=true := by
  induction bits generalizing p x with
  | nil =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have b := a.2 _ h
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ a.1)] at b
    exact ⟨rfl,b⟩
  | cons c cs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    have b : (c || !x.testBit 0)=true := by
      rw [initial x p.width 0 a.1.1]
      cases e : c
      · have i := a.1.2
        rw [e,Bool.false_or,List.all_eq_true] at i
        exact i _ h
      rfl
    rw [Twelve.allowed,b,Bool.true_and,feed]
    exact ih (include_next h c cap) a.2

theorem load {x y n cap m t : Nat} {test : Nat → Bool} (h : x%2^n=y)
    (a : check cap m test (bits t) ⟨n+15,[block y]⟩=true) :
    safe t (block x)=true ∧ test (go t (block x)%2^m)=true :=
  sound (p:=⟨n+15,[block y]⟩) (x:=block x) (bits t)
    (List.mem_singleton.mpr (Cover.match_start true h)) a

end Short

def Switch (x : Nat) := x%2^23=0x137890
private def Mid (x : Nat) := x%2^20=0xae6b0
def Fast (x : Nat) := x%2^20=0xc46b0

def accelerate (x : Nat) := x ^^^ 2^3
def fastStep (x : Nat) := go 4 (block x)
def fastAfter := iterateSource fastStep

variable {x : Nat}

theorem Word.front (h : Word 7 x) : x%2^23=0x137898 := by
  have a : (List.range (Cover.count (family 7))).all (fun i =>
      decide (23≤Cover.width (family 7) i) && (Cover.word (family 7) i%2^23==0x137898))=true :=
    by decide +kernel
  obtain ⟨i,l,m⟩ := h
  have b := List.all_eq_true.mp a _ (List.mem_range.mpr l)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  rw [←m,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ b.1)] at b
  exact b.2

theorem changed {n y : Nat} (h : x%2^n=y) (j : Nat) :
    (x ^^^ 2^j)%2^n=(y ^^^ 2^j)%2^n := by
  apply Match.clip
  intro k hk
  rw [Nat.testBit_xor,Nat.testBit_xor,Match.same h k hk]

theorem Word.accelerated (h : Word 7 x) : Switch (accelerate x) := by
  rw [Switch,accelerate,changed h.front];rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
private theorem sequences :
    Short.check 3 20 (· == 0xae6b0) (bits 4) ⟨23+15,[block 0x137890]⟩=true ∧
    Short.check 3 20 (· == 0xc46b0) (bits 4) ⟨20+15,[block 0xae6b0]⟩=true ∧
    Short.check 3 20 (· == 0xc46b0) (bits 4) ⟨20+15,[block 0xc46b0]⟩=true := by
  decide +kernel

private theorem Switch.step (h : Switch x) :
    safe 4 (block x)=true ∧ Mid (fastStep x) := by
  obtain ⟨a,b⟩ := Short.load h sequences.1
  exact ⟨a,beq_iff_eq.mp b⟩

private theorem Mid.step (h : Mid x) :
    safe 4 (block x)=true ∧ Fast (fastStep x) := by
  obtain ⟨a,b⟩ := Short.load h sequences.2.1
  exact ⟨a,beq_iff_eq.mp b⟩

theorem Fast.step (h : Fast x) :
    safe 4 (block x)=true ∧ Fast (fastStep x) := by
  obtain ⟨a,b⟩ := Short.load h sequences.2.2
  exact ⟨a,beq_iff_eq.mp b⟩

theorem Fast.drain (h : Fast x) (d k : Nat) :
    safe (4*d) (pack (k+d) x)=true ∧ go (4*d) (pack (k+d) x)=pack k (fastAfter x d) ∧
    Fast (fastAfter x d) := by
  induction d generalizing x with
  | zero => exact ⟨rfl,rfl,h⟩
  | succ d ih =>
    obtain ⟨p,q⟩ := shifted h.step.1 (k+d)
    rw [Nat.mul_succ,Nat.add_comm (4*d),←Nat.add_assoc,(together _ _ _).1,
      (together _ _ _).2,p,q,Bool.true_and]
    exact ih h.step.2

theorem Switch.drain (h : Switch x) (d k : Nat) :
    safe (4*(d+2)) (pack (k+(d+2)) x)=true ∧
    go (4*(d+2)) (pack (k+(d+2)) x)=pack k (fastAfter x (d+2)) ∧
    Fast (fastAfter x (d+2)) := by
  obtain ⟨a,b⟩ := shifted h.step.1 (k+d+1)
  obtain ⟨p,q⟩ := shifted h.step.2.step.1 (k+d)
  rw [show go 4 (block x)=fastStep x from rfl] at b
  rw [show k+(d+2)=k+d+1+1 by omega,show 4*(d+2)=4+(4+4*d) by omega,
    (together _ _ _).1,(together _ _ _).2,a,b,Bool.true_and,
    (together _ _ _).1,(together _ _ _).2,p,q,Bool.true_and]
  exact h.step.2.step.2.drain _ _

theorem Switch.report (h : Switch x) (d : Nat) :
    First (seed (d+2) x) (36*(d+2)+8) := by
  obtain ⟨a,b,c⟩ := h.drain d 0
  rw [Nat.zero_add] at a b
  have t := follow a
  rw [b,show 9*(4*(d+2))=36*(d+2) by omega,pack] at t
  apply t.completes
  apply exit
  rw [fire_match ((Match.same (n:=20) c).restrict (by decide)) (by decide)]
  decide +kernel

end Rule30.Watched.Control.Fifteen
