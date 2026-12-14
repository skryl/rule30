import Rule30.TransitTimedPop

/-!
A fixed Queue header and a trial time suffice to try the two-cell
address scan, isolated pop samples and timed end detector. The tests
give exactly the launches of the original construction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Timed.Binary
open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Queue (someUpTo someBit anyBound anyBit data install panel read board signals budget)
open Ruler (frame)

def event (size d : Nat) (x : Row) (t : Nat) :=
  let q := board d x
  someUpTo t fun j => someBit fun b => someUpTo t fun a =>
    pop q x j (some b) a &&
    write q (q.after x a) (if b then read size d x j else 0) (j+3) (t-a)

theorem checked {p : Program} {c : Config p} {x : Row} (h : Queue.State c x) (t : Nat) :
    event p.size (data p).length x t=true ↔ Queue.Event p.size (data p).length x false t := by
  obtain ⟨j,_,rfl⟩ := h
  let q := panel p
  rw [event,Queue.Event,(Queue.hardware ..).1,if_neg (by decide)]
  have valid (i a : Nat) (b : Bool)
      (g : q.Pop (install p j c.tape) i (some b) a) (e : Nat) :
      let m := if b then read p.size (data p).length (install p j c.tape) i else 0
      write q (q.after (install p j c.tape) a) m (i+3) e=true ↔
        q.Extend (q.after (install p j c.tape) a) m e := by
    have z := q.unique g.1 (q.touched j c.tape)
    obtain ⟨w,u⟩ := q.surviving g
    have y : (if b then read p.size (data p).length (install p j c.tape) i else 0)=
        signals (Queue.production p j b) := by
      rw [z,(Queue.hardware ..).2]
      cases b <;> simp [Queue.production,signals,Queue.body]
    dsimp only
    rw [y,z,install,u,equivalent]
  simp only [anyBound,anyBit,Bool.and_eq_true,install,popCheck]
  constructor
  · rintro ⟨i,_,b,a,u,g,v⟩
    exact ⟨_,_,_,t-a,g,(valid i a b g _).mp v,by omega⟩
  rintro ⟨i,b,a,e,g,v,rfl⟩
  have f := q.popBound g
  exact ⟨i,by omega,b,a,by omega,g,by rw [Nat.add_sub_cancel_left];exact (valid i a b g e).mpr v⟩

def mark (size d phase : Nat) (x : Row) (t : Nat) :=
  someUpTo t fun j =>
    decide (j/3%size=phase) && pop (board d x) x j (some true) t

theorem markedAt {p : Program} {c : Config p} {x : Row} (h : Queue.State c x)
    (k t : Nat) :
    mark p.size (data p).length k x t=Queue.markedAt p.size (data p).length k x t := by
  obtain ⟨_,_,rfl⟩ := h
  rw [mark,Queue.markedAt,(Queue.hardware ..).1,Bool.eq_iff_iff]
  simp only [anyBound,Bool.and_eq_true,install,popCheck,Queue.Panel.readPop]

def atStep (size d phase : Nat) : Nat → Row → Nat → Bool
  | 0, x, t => someUpTo t fun a =>
      decide (0<a ∧ budget d a=t) && mark size d phase x a
  | m+1, x, t => someUpTo t fun a =>
      decide (0<a ∧ budget d a≤t) && event size d x a &&
        atStep size d phase m (frame x (budget d a)) (t-budget d a)

def announce (size d phase : Nat) (x : Row) (t : Nat) :=
  someUpTo t fun m => atStep size d phase m x t

theorem same {p : Program} {c : Config p} {x : Row} (h : Queue.State c x)
    (k m t : Nat) :
    atStep p.size (data p).length k m x t=Queue.atStep p.size (data p).length k m x t := by
  induction m generalizing c x t with
  | zero => simp only [atStep,Queue.atStep,markedAt h]
  | succ m ih =>
    rw [Bool.eq_iff_iff]
    simp only [atStep,Queue.atStep,anyBound,Bool.and_eq_true,checked h,
      Queue.checked h,budget,←Queue.clockTicks _ x]
    constructor <;> rintro ⟨a,u,⟨v,g⟩,r⟩ <;> refine ⟨a,u,⟨v,g⟩,?_⟩
    · rwa [ih (Queue.guarded h g).2] at r
    rwa [ih (Queue.guarded h g).2]

theorem correct (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, announce p.prog.size (data p.prog).length p.mark.val
        ((Queue.code p.prog).row w) t=true := by
  rw [Queue.marked]
  simp only [announce,Queue.announce,same (Queue.ready p.prog w)]

end Rule30.Rotor.Front.Pair.Compass.Timed.Binary
