import Rule30.MovingReelWeaveRun

/-!
An observer may inspect the same two sites at the same cadence
to check the actual ternary residue written and consumed by Bobbin.
The detector itself is continuous and needs no such observations.
-/
namespace Rule30.MovingReel.Weave
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open ForwardLoom.Bobbin.Fifo (Digit)
open Cancel.Feedback

def early (n : Nat) := visit 0 (firstSlot n)
def late (n : Nat) := visit 0 (firstSlot n+1)
def code (z : Row) (n : Nat) : Digit :=
  if run z (early n) 5 then 1 else if run z (late n) 4 then 3 else 0

variable {z : Row} {s n : Nat} {u v : Data} {c : Cell}

theorem cadence (n : Nat) : early n=446+143*n ∧ late n=457+143*n := by
  unfold early late visit firstSlot Cancel.base
  constructor <;> omega

theorem Live.firstBit (a : Live z n (c::v) s) :
    run z (early n) 5=decide (value c=1) := by
  have h : s≤visit 0 (firstSlot n) := Nat.le_trans (Nat.le_add_right _ _) a.room.2
  have q := (a.gate.ready.pins h (range _ _).1).2.1
  rw [Cascade.look,←run_add,Nat.add_sub_of_le h] at q
  rw [early,q]
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> simp [slot,value,Bool.toNat] <;> omega

theorem Live.waiting (a : Live z n v s) {i : Nat} (t : s≤visit 0 i) (h : i<firstSlot n) :
    run z (visit 0 i) 4=false := by
  obtain ⟨j,ns,e,g⟩ : ∃j ns,slots n v=j::ns ∧ firstSlot n≤j := by
    cases v with
    | nil => exact ⟨_,_,rfl,Nat.le_refl _⟩
    | cons c v => exact ⟨_,_,rfl,(range n c).1⟩
  have b := a.ready
  rw [e] at b
  have f := (b.pins t (Nat.le_of_lt (Nat.lt_of_lt_of_le h g))).1
  rw [Cascade.look,←run_add,Nat.add_sub_of_le t,decide_eq_false (by omega),Bool.false_and] at f
  exact f

theorem Live.secondBit (a : Live z n (c::v) s) :
    run z (late n) 4=decide (value c=3) := by
  by_cases e : firstSlot n=slot n c
  · have b : c.1=c.2 := by
      unfold slot at e
      cases f : c.1 <;> cases g : c.2 <;> simp [f,g,Bool.toNat] at e ⊢
    have l : finish 0 (slot n c)≤late n := by rw [←e];unfold late finish visit;omega
    rw [late,(a.renew b).waiting l (by unfold firstSlot;omega),decide_eq_decide.mpr (erased c),decide_eq_false (by simp [b])]
  have g := (range n c).1
  have f := a.room.2
  have h : s≤visit 0 (firstSlot n+1) := by unfold visit at *;omega
  have q := (a.gate.ready.pins h (show firstSlot n+1≤slot n c by omega)).1
  rw [Cascade.look,←run_add,Nat.add_sub_of_le h] at q
  rw [late,q,decide_eq_decide.mpr (erased c)]
  by_cases t : firstSlot n+1=slot n c
  · rw [decide_eq_true t,Bool.true_and,t,readSlot]
  rw [decide_eq_false t,Bool.false_and]
  unfold slot at t
  cases b : c.1 <;> cases d : c.2 <;> simp [b,d,Bool.toNat] at t ⊢

theorem Live.read (a : Live z n (c::v) s) : code z n=value c := by
  rw [code,a.firstBit,a.secondBit]
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> rfl

theorem recurrence (h : equal u=true) (c : Cell) (v : Data) :
    let w := u++c::v
    let r := code (seed w) u.length
    (∃x,Bead.At (input w) (when w u.length 0) 1 (offset 2 c) x) ∧
    ForwardLoom.Bobbin.Fifo.put (offset 2 c) 1=[r] ∧
    (∃y,Bead.At (input w) (when w u.length 1) r (offset 1 c) y) ∧
    state w u.length 2=fresh v (decide (r≠3)) := by
  obtain ⟨_,a⟩ := reached h (c::v)
  dsimp only
  rw [a.read,follow h]
  refine ⟨(commands h c v).1,(writeOne c).1,(commands h c v).2,?_⟩
  congr 1
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> decide

theorem Live.through (a : Live z n v s) {t : Nat} (l : t≤early n) :
    ¬detector.fires (run z t) := by
  by_cases b : t≤s
  · exact a.dark t b
  obtain ⟨j,ns,e,g⟩ : ∃j ns,slots n v=j::ns ∧ firstSlot n≤j := by
    cases v with
    | nil => exact ⟨_,_,rfl,Nat.le_refl _⟩
    | cons c v => exact ⟨_,_,rfl,(range n c).1⟩
  have r := a.ready
  rw [e] at r
  have h := a.room.2
  unfold early visit at l
  unfold visit at h
  have p := r.dark (k:=t-s) (by unfold finish visit;omega) (by unfold visit;omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at p
  exact fun f=>p ((Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires _).mp f)

theorem same (c : Cell) : (c.1==c.2)=(!decide (c.1≠c.2)) := by
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> decide

theorem correlated (h : equal u=true) (c : Cell) (v : Data) :
    let z := seed (u++c::v)
    let p := run z (late u.length) 4
    state (u++c::v) u.length 2=fresh v (!p) ∧
      (p=true ↔ detector.fires (run z (request u.length))) := by
  obtain ⟨_,a⟩ := reached h (c::v)
  dsimp only
  rw [a.secondBit,follow h,decide_eq_decide.mpr (erased c)]
  constructor
  · exact congrArg (fresh v) (same c)
  constructor
  · intro e
    exact (Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires _).mpr
      (a.exit (of_decide_eq_true e)).1.1
  intro e
  apply decide_eq_true
  intro l
  exact (a.renew l).through (by rw [(cadence _).1];unfold request;omega) e

end Rule30.MovingReel.Weave
