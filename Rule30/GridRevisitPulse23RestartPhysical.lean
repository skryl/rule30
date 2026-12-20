import Rule30.GridRevisitPulse23RestartChain

/-!
Absolute sites and strictly ordered forward Rule 30 times for the dispatch wire and any later wire. Replacing the former in the physical row changes the count used by the whole remaining computation. The unedited theorem uses no replacement.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart
namespace Orbit

def room (d n : Nat) (v : Block) (u : Code) :=
  n+rays v+span u+d+ticks v+delay u+32

def first (d n : Nat) (v : Block) (u : Code) :=
  RingScan.date (room d n v u) (d+1)

def extra (v : Block) (u : Code) := 26+cost v+delay u+1
def last (d n : Nat) (v : Block) (u : Code) :=
  RingScan.date (room d n v u+1) (d+1+extra v u)

def pin (d n : Nat) (v : Block) (u : Code) : Int :=
  ↑(first d n v u)-↑(n+8 : Nat)

def ray (n : Nat) (v : Block) (u : Code) := n+rays v+span u+8
def out (d n : Nat) (v : Block) (u : Code) : Int :=
  ↑(last d n v u)-↑(ray n v u)

def trial (x : Tape) (d n : Nat) (v : Block) (u : Code) (b : Bool) :=
  Rec.trial (row x) (first d n v u) (pin d n v u) b

def validFor (v : Block) (u : Code) (b : Bool) :=
  Legal v b.toNat ∧ fit u (value v b.toNat)
def output (v : Block) (u : Code) (b : Bool) := answer u (value v b.toNat)==0

variable {x s : Tape} {d n k : Nat} {v : Block} {u : Code} {b : Bool}

theorem order (d n : Nat) (v : Block) (u : Code) :
    first d n v u<last d n v u :=
  (Rec.elapsed (fun _ => false) (room d n v u) (room d n v u+1) (d+1)
    (extra v u) 0 (by unfold room ticks extra;omega) (by omega) (by unfold room;omega)).1

theorem pinAt (h : Counts (passes x d) n k)
    (z : drop (passes x d) n=switch v (load u (pack s))) :
    Rule30.run (row x) (first d n v u) (pin d n v u)=(k==0) := by
  have e := observe x (room d n v u) (d+1) (n+8) (by unfold room;omega) (by unfold room;omega)
  rw [passes_add] at e
  simpa only [first,pin,atTime,Cascade.frame,Int.zero_add] using e.trans (write h z).pin

private theorem continueWith (h : Contact x n b (compile v (load u (pack s))))
    (l : validFor v u b) : passes x (extra v u) (ray n v u)=output v u b := by
  obtain ⟨p,q⟩ := h.consume l.1
  obtain ⟨a,c⟩ := Restart.run p q l.2
  rw [extra,passes_add,passes_add x (26+cost v)]
  exact (write a c).pin

theorem unedited (h : Counts (passes x d) n k)
    (z : drop (passes x d) n=switch v (load u (pack s)))
    (l : validFor v u (k==0)) :
    Rule30.run (row x) (last d n v u) (out d n v u)=output v u (k==0) := by
  have e := observe x (room d n v u+1) (d+1+extra v u) (ray n v u)
    (by unfold room extra ticks;omega) (by unfold room ray;omega)
  rw [passes_add,passes_add x d] at e
  simpa only [out,last,atTime,Cascade.frame,Int.zero_add] using
    e.trans (continueWith (write h z) l)

theorem only (h : Counts (passes x d) n k)
    (z : drop (passes x d) n=switch v (load u (pack s))) (b : Bool) (i : Int) :
    trial x d n v u b i≠Rule30.run (row x) (first d n v u) i ↔
      i=pin d n v u ∧ b≠(k==0) := by
  by_cases e : i=pin d n v u
  · subst i;simp [trial,Rec.trial,pinAt h z]
  simp [trial,Rec.trial,e]

theorem forced (h : Counts (passes x d) n k)
    (z : drop (passes x d) n=switch v (load u (pack s)))
    (l : validFor v u b) :
    Rule30.run (trial x d n v u b) (last d n v u-first d n v u)
      (out d n v u)=output v u b := by
  let m := room d n v u
  let y := Rec.edited x (n+8) (first d n v u) b
  have a (i : Nat) (hi : i<m) :
      y i=setPin (scan (passes x d)) (n+8) b i := by
    rw [show y=Rec.edited x _ _ _ from rfl,Rec.edited,replace,setPin,first,
      observe _ _ _ _ (by unfold m room;omega) hi,passes_add]
    rfl
  have j : ray n v u<m := by unfold m ray room;omega
  have e := Rec.elapsed y m (m+1) (d+1) (extra v u) (ray n v u)
    (by unfold m room ticks extra;omega) (by omega) j
  exact (Rec.placed _ _ _ _ _ _ (Nat.le_of_lt e.1)).symm.trans
    (e.2.trans ((Rec.equalPasses a _ _ j).trans (continueWith ((write h z).change b) l)))

end Orbit
end Restart

end Rule30.Grid.Revisit.Pulse23
