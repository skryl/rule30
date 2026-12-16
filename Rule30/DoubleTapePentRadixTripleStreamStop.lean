import Rule30.DoubleTapePentRadixTripleStreamRelease

/-! Once a gate result is low, later literals cannot restart the
queue. This includes changes to either or both of the operand writes. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Pair (bits)
open Hub (replace)
open Seven (splice)
open Seven.Six (Reports)

theorem replace_self (x : Row) (j : Int) : replace x j (x j)=x := by
  funext i
  rw [replace]
  split
  next l => rw [l]
  rfl

variable {x y : Row} {g : Gate} {d : Data} {i : Value} {p : Schedule}

theorem Visit.singleA (s : Visit x i g d y) (l : Hub.first i=true) (a : Bool) :
    Packet (run (putA x a) 5189) y (bits a d.2 (eval g a d.2)) := by
  have h := s.gate l a d.2
  have e : putAB x a d.2=run (putA x a) 2041 := by
    rw [putAB]
    exact (congrArg (replace _ 1460) h.1.symm).trans (replace_self _ _)
  have q := h.2.2
  rwa [e,←run_add] at q

theorem Visit.singleB (s : Visit x i g d y) (l : Hub.first i=true) (b : Bool) :
    Packet (run (putB x b) 3148) y (bits d.1 b (eval g d.1 b)) := by
  have h := (s.gate l d.1 b).2.2
  have w := s.pins.2.2.1
  rw [l,Bool.true_and] at w
  have e : putA x d.1=run x 64348 := by rw [putA,←w,replace_self]
  rwa [putAB,e,←run_add] at h

theorem Schedule.asleep (p : Schedule) (n : Nat) : (p.operations n).next 4=4 := by
  rw [Schedule.operations]
  split
  · change store _ false _ _=4
    simp only [store,Bool.false_and]
    rfl
  rfl

theorem Schedule.stopped (p : Schedule) (n r : Nat) :
    state (Station.maps p.operations) n 4 r=4 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [state,ih];exact p.asleep _

theorem Schedule.onward (p : Schedule) (n r : Nat) (i : Value) :
    state (Station.maps p.operations) n i (r+1)=
      state (Station.maps p.operations) (n+1) ((p.operations n).next i) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [state,ih,state,show n+(r+1)=n+1+r by omega]

def extra (a b : Bool) : Nat := if b then 2 else if a then 1 else 0

theorem Schedule.afterZero (p : Schedule) (m r : Nat) (a b : Bool) :
    state (Station.maps p.operations) (3*m+1) (bits a b false) r=4 ↔ extra a b≤r := by
  have drop (i : Value) : (Triple.control Tag.pop).next i=advance Tag.pop i := rfl
  cases r with
  | zero =>
    rw [state]
    cases a <;> cases b <;> decide
  | succ r =>
    rw [Schedule.onward,p.phase1,drop,Tag.erase]
    cases r with
    | zero =>
      rw [state]
      cases a <;> cases b <;> decide
    | succ r =>
      rw [Schedule.onward,p.phase2,drop,Tag.erase]
      exact iff_of_true (p.stopped _ _) (by unfold extra;split <;> first | omega | split <;> omega)

theorem Installed.stop {z : Row} {m t l : Nat} {a b : Bool}
    (s : Installed x p) (q : Tag.Quiet x)
    (h : Station.Ready (run z l) p.operations (3*m+1) (bits a b false))
    (u : t+l=period) (v : l≤9063) :
    Reports (splice x z (3*m) t) (3*m+1+extra a b) := by
  have g : Station.Restart x z (3*m) t l p.operations 0 (bits a b false) :=
    ⟨s,fun i => (q i).1,h,u,v⟩
  intro i
  have e : (∃r,i=anchor (3*m+1+r) ∧
      state (Station.maps p.operations) (3*m+1) (bits a b false) r=4) ↔
      ∃k,3*m+1+extra a b≤k ∧ i=anchor k := by
    constructor
    · rintro ⟨r,w,f⟩
      exact ⟨3*m+1+r,Nat.add_le_add_left ((p.afterZero _ _ _ _).mp f) _,w⟩
    rintro ⟨k,w,f⟩
    exact ⟨k-(3*m+1),by rw [Nat.add_sub_of_le (by omega)];exact f,
      (p.afterZero _ _ _ _).mpr (by omega)⟩
  exact ⟨(g.vertical i).trans e,(g.spatial i).trans e⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
