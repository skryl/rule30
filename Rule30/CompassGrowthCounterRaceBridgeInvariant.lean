import Rule30.CompassGrowthCounterRaceBridgeStation

/-!
Only the branch samples, the corresponding credits and the
all-time trace enter the simulation invariant. The post-wave
phase accepts any eternally silent row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open ForwardLoom.Scale (detector)

structure Valid (p : Int) (x q r : Nat) (z : Row) : Prop where
  first : ∀i≤x,probe p (run z (turn i))=decide (i≠x)
  paid : ∀i<x,run z (turn i+1) p=false
  debit : ∀i≤q,run z (visit x i+1) (site p i)=decide (i=q)
  credit : ∀i<q,run z (visit x i+1+1) (site p i+1)=true
  late : launch x<r
  trace : ∀t,detector.fires (run z t) ↔ t=r ∧ q=0

variable {p : Int} {x y m i q r t : Nat} {z : Row}

theorem valid (h : x≤y) (l : x≤m) :
    Valid (port m) x (y-x) (report m x) (physical m x y) := by
  refine ⟨fun _ b => gate h b,?_,?_,?_,?_,?_⟩
  · intro i a
    rw [pair (by omega) (by omega),decide_eq_false (by omega)]
  · intro i a
    rw [sample (by omega),decide_eq_decide]
    omega
  · intro i a
    exact pay (by omega)
  · unfold report release Relay.residual
    omega
  intro t
  rw [Bridge.exact l h]
  omega

theorem later (a : ¬detector.eventually z) (k : Nat) :
    ¬detector.eventually (run z k) := by
  rintro ⟨u,h⟩
  exact a ⟨k+u,by rw [run_add];exact h⟩

theorem Valid.quiet (a : Valid p x q r z) (l : t≤launch x) : ¬detector.fires (run z t) := by
  have := a.late
  rw [a.trace]
  omega

theorem Valid.never (a : Valid p x q r z) (l : 0<q) : ¬detector.eventually z := by
  rintro ⟨u,f⟩
  have := ((a.trace u).mp f).2
  omega

theorem Valid.tie (a : Valid p x 0 r z) : detector.eventually (run z (launch x+1)) := by
  have := a.late
  refine ⟨r-(launch x+1),?_⟩
  rw [←run_add,Nat.add_sub_of_le (by omega),a.trace]
  exact ⟨rfl,rfl⟩

inductive At : State → Place → Row → Prop
  | down {p : Int} {x q r i : Nat} {z : Row} (a : Valid p x q r z) (l : i≤x) :
      At (down x (x+q) i) (home p) (run z (turn i))
  | pair {p : Int} {x q r i : Nat} {z : Row} (a : Valid p x q r z) (l : i<x) :
      At (paired x (x+q) i) (home p) (run z (turn i+1))
  | spend {p : Int} {x q r i : Nat} {z : Row} (a : Valid p x q r z) (l : i≤q) :
      At (spend q i) (tracked p i) (run z (visit x i+1))
  | grant {p : Int} {x q r i : Nat} {z : Row} (a : Valid p x q r z) (l : i<q) :
      At (grant q i) (writing p i) (run z (visit x i+1+1))
  | back {p : Int} {d : Bool} {q i : Nat} {z : Row} (l : i≤q) (a : ¬detector.eventually z) :
      At (back d q i) (reading d p q i) z
  | give {p : Int} {d : Bool} {q i : Nat} {z : Row} (l : i<q) (a : ¬detector.eventually z) :
      At (give d q i) (loading d p q i) z
  | more {p : Int} {d : Bool} {q : Nat} {z : Row} (a : ¬detector.eventually z) :
      At (more d q) (aligned d p (286*q)) z
  | stop {p : Int} {z : Row} (a : detector.eventually z) : At stop (home p) z

def Advances (c : State) (f : Place) (z : Row) : Prop :=
  ∃ (k : Nat) (f' : Place),Follows c.pc f z (single c).pc f' k ∧
    At (single c) f' (run z k) ∧ ∀ u<k,¬detector.fires (run z u)

theorem enter (a : Valid p x q r z) : At (down x (x+q) 0) (home p) z :=
  .down a (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
