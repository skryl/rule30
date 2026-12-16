import Rule30.MovingReelSparkPins

/-!
At a pulse, the marker at 9 and the raw input at 5 meet. Eleven
ticks later the carry is at 6. A successful return at 9 persists
through every intervening zero, including indefinitely many after
the physical input is over.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector fires)
open Cancel.Feedback
open Cascade (Ready)
open ForwardLoom.Bobbin.Fifo (put)

variable {z : Row} {s n : Nat} {u v : Word} {a b : Bool}

theorem Port.carry (h : Port z s n (true::u) true) : run z (done n) 6=true := by
  have r : Ready 0 s (key n::slots (n+1) u) (run z s) := h.ready
  have e : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) h.room
  have m := r.mount e
  have q := ((r.ideal.contact e).track (Nat.le_refl _)).2
  rw [armed] at q
  have f := (launch q).1
  rw [←run_add,show visit 0 (key n)-s+11=Cascade.gap 0 s (key n) by
    unfold Cascade.gap finish;omega,←m.above (by omega),←run_add,Cascade.gap_end e] at f
  exact f

theorem Port.returned (h : Port z s n (b::u) a) (l : (a && b)=false) :
    ∃t≤done n,Port z t (n+1) u (a || b) := by
  cases b
  · refine ⟨s,?_,by simpa using h.skip⟩
    have e := h.room;rw [(dates n).2];omega
  cases a
  · exact ⟨_,Nat.le_refl _,h.write⟩
  contradiction

theorem Port.logic (h : Port z s n (b::u) a) :
    run z (done n) 6=(a && b) ∧
    ((a && b)=false → run z (done n) 9=(a || b) ∧ run z (clock (n+1)) 9=(a || b)) := by
  cases e : a && b
  · obtain ⟨t,l,g⟩ := h.returned e
    have p := more n
    have d : done n%11=6 := by rw [(dates n).2,(dates n).1];omega
    have r := g.hold l (by omega) d
    exact ⟨r.1,fun _=>⟨r.2,(g.hold (by omega) (Nat.le_refl _)
      (by rw [(dates _).1];omega)).2⟩⟩
  obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp e
  exact ⟨h.carry,by simp⟩

theorem circuit (h : u.count true=a.toNat) (b : Bool) (v : Word) :
    let w := u++b::v
    let z := seed w
    let n := u.length
    let r := run z (clock n) 9
    let d := run z (clock n) 5
    let carry := run z (done n) 6
    (∃x,Bead.At (input w) (time w n 0) (digit r) (phaseAt d) x) ∧
    put (phaseAt d) (digit r)=[value r d] ∧
    (∃y,Bead.At (input w) (time w n 1) (value r d) 0 y) ∧
    carry=(r && d) ∧
    (carry=true → Rotor.Front.Pair.Compass.Queue.Flare.first z (477+143*n)) ∧
    (carry=false → queue w n 2=state v (run z (clock (n+1)) 9) true) := by
  obtain ⟨s,p⟩ := reached h (b::v)
  obtain ⟨q,r,t,_⟩ := commands h b v
  dsimp only
  rw [p.pins.1,p.pins.2,p.logic.1]
  refine ⟨q,r,t,rfl,?_,?_⟩
  · intro e
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp e
    exact p.exit
  intro e
  rw [follow h,(p.logic.2 e).2,e];rfl

theorem retained (h : u.count true=a.toNat) (k : Nat) :
    run (seed u) (clock (u.length+k)) 9=a := by
  have e : (u++List.replicate k false).count true=a.toNat := by
    rw [List.count_append,h]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,List.count_cons,ih]
  obtain ⟨_,p⟩ := reached e []
  rw [List.append_nil,List.length_append,List.length_replicate,unchanged] at p
  exact (p.hold (Nat.le_trans (Nat.le_add_right _ _) p.room) (Nat.le_refl _)
    (by rw [(dates _).1];omega)).2

end Rule30.MovingReel.Spark
