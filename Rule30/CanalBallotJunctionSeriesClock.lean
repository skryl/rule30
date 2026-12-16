import Rule30.CanalBallotJunctionSeries

/-! Place all tests on one row with the same fixed output column.
Matched repairs do not postpone the first report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {b i : Int} {p q e u v f g : Bool} {k m t : Nat} {l : List Bool}

theorem follows (x : Row) (b : Int) (e u v f g : Bool) (l : List Bool) (t : Nat)
    (a : i≤b-205-82*↑l.length) :
    let y := resume (path x (b-41) e u v) b l f g
    y (t+1) i=Rule30.step (y t) i := by
  dsimp only
  by_cases r : t<548
  · rw [resume,if_pos (by omega),resume,if_pos (by omega)]
    exact step _ _ _ _ _ _ (by omega)
  by_cases z : t=548
  · subst t
    rw [resume,if_neg (by decide),resume,if_pos (by decide)]
    change Repair.series f g l _ _ 0 i=_
    rw [Repair.initial _ _ _ _ _ (by omega)]
    exact step _ _ _ _ _ 548 (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 549≤t by omega)
  rw [Nat.add_assoc,inside,inside]
  exact Repair.seriesStep _ _ _ _ _ _ a

theorem Seed.pastClock (h : Seed x (post m) p q) (a : 5+2*l.length≤13*m)
    (z : ∀i<t,¬hit (resume (path x (post m-41) e u v) (post m) l f g i) 0) :
    Lower (resume (path x (post m-41) e u v) (post m) l f g t) 0 (11+t) := by
  induction t with
  | zero =>
    rw [resume,if_pos (by decide)]
    exact h.clock (by omega) (fun _ i => by omega)
  | succ t ih =>
    have w := (ih (fun j r => z j (by omega))).next (z t (by omega))
    intro i
    rw [follows _ _ _ _ _ _ _ _ _ (by unfold post;omega),←Nat.add_assoc]
    exact w i

theorem Seed.prior (h : Seed x (post m) p q) (a : 5+2*l.length≤13*m)
    (c : allowed e u v=true) (r : result p q e u v=true) (f g : Bool) (w : t<549) :
    ¬hit (resume (path x (post m-41) e u v) (post m) l f g t) 0 := by
  rw [resume,if_pos w]
  have z := (h.deliver c r (13*m-1)).1.2 t (by omega)
  dsimp only at z
  rwa [show post m-41-41*↑(13*m-1:Nat)=0 by unfold post;omega] at z

theorem Seed.fixed (h : Seed x (post m) p q) (a : 5+2*l.length≤13*m)
    (c : allowed e u v=true) (r : result p q e u v=true) (f : Bool) :
    Cycle.Miss (resume (path x (post m-41) e u v) (post m) l f f) (1677*m+8) := by
  let y := resume (path x (post m-41) e u v) (post m) l f f
  let j := 129*m-1
  let z := 13*m-(5+2*l.length)
  let t := 258*l.length+96+129*z
  have date : Cycle.date j+5=549+t := by unfold Cycle.date t z j;omega
  obtain ⟨w,b,q⟩ := (h.repair c r).positive f l z
  rw [show post m-205-82*↑l.length-41*↑z=0 by unfold post z;omega] at w b
  have d : Pulse (y (Cycle.date j+5)) 0 := by
    rw [date];unfold y;rw [inside];exact b
  have keep (i : Nat) : y (Cycle.date j+5+i)=run (y (Cycle.date j+5)) i := by
    rw [date,Nat.add_assoc];unfold y;rw [inside,inside,q]
  have before (i : Nat) (g : i<Cycle.date j+5) : ¬hit (y i) 0 := by
    rw [date] at g
    by_cases m : i<549
    · exact h.prior a c r f f m
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
    unfold y
    rw [inside]
    exact w.2 n (by unfold t at g;omega)
  have out := Cycle.fromZero (j:=j) (y:=y)
    (fun i g => h.pastClock a (t:=i) (fun k b => before k (by omega)) 3)
    ⟨d.1,d.now.2⟩ keep
  rw [show 1677*m+8=Cycle.date j+13 by unfold j Cycle.date;omega]
  exact out.2.2.2

theorem Seed.cancel (h : Seed x (post m) p q) (a : 5+2*l.length≤13*m)
    (c : allowed e u v=true) (r : result p q e u v=true) (f : Bool) (t : Nat) :
    ¬Cycle.alarm (resume (path x (post m-41) e u v) (post m) l f (!f)) t := by
  have z := (h.repair c r).negative f l (13*m-(5+2*l.length))
  rw [show post m-205-82*↑l.length-41*↑(13*m-(5+2*l.length):Nat)=0 by unfold post;omega] at z
  apply Cycle.dormant
  intro i _
  refine h.pastClock a (t:=i) (fun k _ => ?_) 3
  by_cases w : k<549
  · exact h.prior a c r f (!f) w
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
  rw [inside]
  exact z n

theorem serial (h : Seed x (post m) p q) (a : 5+2*l.length≤13*m)
    (c : allowed e u v=true) (r : result p q e u v=true) (f g : Bool) :
    let y := resume (path x (post m-41) e u v) (post m) l f g
    ((∃t,Cycle.alarm y t) ↔ ∀k,¬Empty y (post m) k) ∧
    (f=g → Cycle.Miss y (1677*m+8)) ∧
    (f≠g → FirstAt (Empty y (post m)) (17+3*l.length)) := by
  by_cases z : f=g
  · subst g
    have w := h.fixed a c r f
    exact ⟨iff_of_true ⟨_,w.2.2.2.1⟩ (h.ongoing c r l f),fun _ => w,
      fun d => False.elim (d rfl)⟩
  rw [show g=(!f) by cases g <;> cases f <;> first | rfl | contradiction]
  have y := h.stop c r l f
  exact ⟨iff_of_false (fun ⟨t,j⟩ => h.cancel a c r f t j) (fun q => q _ y.1),
    fun d => False.elim (by cases f <;> contradiction),fun _ => y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
