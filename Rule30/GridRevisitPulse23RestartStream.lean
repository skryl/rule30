import Rule30.GridRevisitPulse23RestartPhysical

/-!
An infinite succession of arithmetic blocks and physical zero tests on one tape. A fixed program gives one common tape for either input. Even a periodic sequence of commands need not give a periodic physical tape by this construction.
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
namespace Stream

abbrev Program := Nat → Block

def cut (f : Program) (j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | u+1 => switch (f j) (cut f (j+1) u)

def stock (f : Program) (j : Nat) : Tape := fun i => cut f j (i+1) i

variable {x y : Tape} {n : Nat}

private theorem filled (h : ∀i<n,x i=y i) (w : Trace) :
    ∀i<n,fillTrace w x i=fillTrace w y i := by
  induction w with
  | nil => exact h
  | cons q w ih => exact fillLocal ih q

private theorem code (h : ∀i<n,x i=y i) (v : Block) :
    ∀i<n,compile v x i=compile v y i := by
  induction v with
  | nil => exact h
  | cons a v ih =>
    intro i l
    rw [compile,compile,Op.block,Op.block,Rec.concat,Rec.concat]
    by_cases e : i<a.width
    · rw [if_pos e,if_pos e]
    rw [if_neg e,if_neg e,filled ih a.fee _ (by omega)]

theorem prefixAgree (h : ∀i<n,x i=y i) (v : Block) :
    ∀i<n+177,switch v x i=switch v y i := by
  have r : ∀i<n+167,body (compile v x) i=body (compile v y) i := by
    intro i l
    rw [body,body,Rec.concat,Rec.concat]
    by_cases e : i<167
    · rw [if_pos e,if_pos e]
    rw [if_neg e,if_neg e,filled (code h v) charge _ (by omega)]
  intro i l
  rw [switch,switch,pack,pack,Rec.concat,Rec.concat]
  by_cases e : i<10
  · rw [if_pos e,if_pos e]
  rw [if_neg e,if_neg e,filled r [hot] _ (by omega)]

variable {f : Program} {j u : Nat}

theorem agree (f : Program) (j u : Nat) :
    ∀v,u≤v → ∀i<177*u,cut f j u i=cut f j v i := by
  induction u generalizing j with
  | zero => intros;omega
  | succ u ih =>
    rintro (_|v) l i e
    · omega
    exact prefixAgree (ih (j+1) v (by omega)) (f j) i (by omega)

theorem advance (f : Program) (j : Nat) :
    stock f j=switch (f j) (stock f (j+1)) := by
  funext i
  show switch (f j) (cut f (j+1) i) i=_
  apply prefixAgree (n:=i) _ (f j) _ (by omega)
  intro r l
  exact (agree f (j+1) (r+1) i (by omega) r (by omega)).symm

def start (b : Bool) (f : Program) := Rec.concat (bits b).testBit 80 (stock f 0)

def count (f : Program) (b : Bool) : Nat → Nat
  | 0 => b.toNat
  | j+1 => action (f j) (count f b j)

def site (f : Program) : Nat → Nat
  | 0 => 80
  | j+1 => site f j + rays (f j)

def used (f : Program) : Nat → Nat
  | 0 => 0
  | j+1 => used f j + ticks (f j)

def Valid (f : Program) (b : Bool) := ∀j, Legal (f j) (count f b j==0).toNat

variable {b : Bool}

theorem enter (l : Valid f b) (j : Nat) :
    Counts (passes (start b f) (used f j)) (site f j) (count f b j) ∧
    drop (passes (start b f) (used f j)) (site f j)=stock f j := by
  induction j with
  | zero =>
    have w : ∀i<80,start b f i=(bits b).testBit i := fun i l => if_pos l
    refine ⟨⟨if b then 1 else 2,(Profile.launch w _).trans ?_⟩,Rec.tail _ _ _⟩
    simp only [count]
    cases b <;> decide +kernel
  | succ j ih =>
    obtain ⟨h,z⟩ := ih
    rw [used,passes_add,site,count]
    exact routeCount h (z.trans (advance f j)) (l j)

theorem wire (l : Valid f b) (j : Nat) :
    Contact (passes (start b f) (used f j+1)) (site f j) (count f b j==0)
      (compile (f j) (stock f (j+1))) := by
  obtain ⟨h,d⟩ := enter l j
  rw [passes_add]
  exact write h (d.trans (advance f j))

theorem same (b : Bool) (f : Program) (i : Nat) (p : i≠79) :
    start b f i=start false f i := by
  rw [start,start,Rec.concat,Rec.concat]
  by_cases h : i<80
  · rw [if_pos h,if_pos h]
    exact (by decide +kernel : ∀q : Bool,∀r : Fin 80, r.val≠79 →
      (bits q).testBit r.val=(bits false).testBit r.val) b ⟨i,h⟩ p
  rw [if_neg h,if_neg h]

end Stream
end Restart

end Rule30.Grid.Revisit.Pulse23
