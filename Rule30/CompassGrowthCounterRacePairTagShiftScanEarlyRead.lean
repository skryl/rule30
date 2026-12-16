import Rule30.CompassGrowthCounterRacePairTagShiftScanEarlySuffix

/-!
Read the ordinary queue on both sides of a two-copy admission.
The command scan uses site 7 to distinguish this admission from
the ordinary extra-zero shift. The output scan uses the unaltered
eastern count and reads sites 8 and 11 independently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early
open Queue.Flare (bit)

def incoming (z : Row) (r : Nat) :=
  (decode z r).map fun w => if pulse z=2 ∧ z 7=true ∧ read z=true then true::false::w else w

def outgoing (z : Row) (r : Nat) :=
  (countAt z r).map fun a =>
    let w := if z 8 then full (a+1) else full a
    if z 11 then false::w else w

def Gives (f : Nat → Option Tape) (w : Tape) :=
  (∃r,f r=some w) ∧ ∀r,f r=none ∨ f r=some w

variable {n k i j r : Nat} {z : Row} {w : Tape}

theorem Gives.unique {f : Nat → Option Tape} {v : Tape}
    (a : Gives f w) (b : Gives f v) : w=v := by
  obtain ⟨r,e⟩ := a.1
  rcases b.2 r with h|h
  · rw [e] at h;contradiction
  exact Option.some.inj (e.symm.trans h)

theorem incoming_of (h : Reads z w) :
    Gives (incoming z) (if pulse z=2 ∧ z 7=true ∧ read z=true then true::false::w else w) := by
  obtain ⟨r,e⟩ := h.1
  refine ⟨⟨r,by rw [incoming,e];rfl⟩,?_⟩
  intro v
  rcases h.2 v with a|a <;> simp only [incoming,a,Option.map] <;> simp

theorem incoming_dry (l : i≤8*block n) :
    Gives (incoming (run (board.row (finite n)) (elapsed i))) (source (finite n) i).tape := by
  have a := incoming_of (unshifted l)
  rw [prepared_dry,←run_add,time] at a ⊢
  change Gives (incoming (sample n i)) _
  change Gives (incoming (sample n i))
    (if pulse (sample n i)=2 ∧ sample n i 7=true ∧ read (sample n i)=true then _ else _) at a
  rw [plain_head l,sample_pulse l,if_neg (by
    rintro ⟨p,_,q⟩
    unfold aligned at q
    rw [key,if_pos (of_decide_eq_true q)] at p
    contradiction)] at a
  exact a

theorem incoming_wet (h : k≤n) (l : i≤4*block k+1) :
    Gives (incoming (run (board.row (extra n k)) (elapsed i))) (source (extra n k) i).tape := by
  have a := incoming_of (live_approach h l)
  rw [prepared_wet h,←run_add,time] at a ⊢
  have e : ¬(pulse (active n k i)=2 ∧ active n k i 7=true ∧ read (active n k i)=true) := by
    rw [active_pulse h,marked_head h]
    rintro ⟨p,g,f⟩
    have m : i%2=1 := by unfold key at p;split at p <;> omega
    have b : i=4*block k+1 := by
      rw [aligned,decide_eq_false (by omega)] at f
      split at f <;> first | contradiction | omega
    subst i
    have q : date (4*block k+1)+1=change (k+1) := by
      have := gate_slot k
      unfold date slot at *;omega
    rw [active,wet,beneath (by unfold amount;omega : k+1<amount n) (by omega) (by decide)] at g
    have f := Race.trace (k+1) (t:=date (4*block k+1)) (d:=1) (by decide) q 9 (by decide)
    rw [show (17:Int)-↑(1:Nat)-↑(9:Nat)=7 by decide] at f
    rw [f] at g;contradiction
  unfold active at e
  rw [if_neg e] at a
  exact a

theorem incoming_edit (l : i<4*block n) :
    Gives (incoming (admit (current n i))) (inserted n i).tape := by
  let v := admit (current n i)
  have p : pulse v=2 := (change_two l).2.2.2.2.2.1
  have g : v 7=true := (local_copy l 7 (by decide)).trans (by decide)
  have f : read v=true := rfl
  have e : Reads v (full (left n (2*i+1))) := by
    obtain ⟨r,m,b,d⟩ := east_view (z:=v) (i:=2*i+1) (n:=n)
      (by omega) (by rw [p,key,if_neg (by omega)]) (by
        intro j h
        rw [sample,date_odd]
        exact (change_two l).2.2.2.2.1 j (by omega) (by omega))
    apply read_of (r:=r)
    rw [decode,b]
    simp only [Option.map]
    rw [d,p,f];rfl
  have b := incoming_of e
  rw [if_pos ⟨p,g,f⟩] at b
  exact b

theorem post_count (l : i<4*block n) :
    ∃r,countAt (resultRow n i) r=some (left n (2*i+1)) := by
  let t := issue i
  have p (u : Nat) : endTest (resultRow n i) u=
      (run (dry n) t (12+↑u) != run ether t (12+↑u)) := by
    rw [endTest,resultRow,periodic,Queue.Flare.same (i:=12+39*↑t+(12+↑u))
      (j:=12+(12+↑u)) (by unfold t issue slot;omega)]
  obtain ⟨j,a,b,e⟩ := edge_difference n t
  obtain ⟨u,rfl⟩ := Int.le.dest (show 12≤j by
    unfold edge head t issue slot amount at a;unfold block at l;omega)
  have q : endTest (resultRow n i) u=true := by rw [p];exact bne_iff_ne.mpr e
  obtain ⟨v,h,g,o⟩ := previous q
  have d : edge n t≤12+↑v := by
    apply Int.le_of_not_gt
    intro f
    have a : run (dry n) t (12+↑v)=run ether t (12+↑v) := before _ _ f
    rw [p,a] at g;simp at g
  refine ⟨u+1,?_⟩
  rw [countAt,o]
  simp only [Option.map,Option.some.injEq]
  unfold edge head t issue slot amount at d b
  unfold left
  unfold block at l ⊢
  omega

theorem known (h : outgoing z r=some w) : Gives (outgoing z) w := by
  refine ⟨⟨r,h⟩,fun m => ?_⟩
  unfold outgoing countAt at h ⊢
  cases p : seek (endTest z) m with
  | none => exact .inl rfl
  | some i =>
    right
    cases e : seek (endTest z) r with
    | none => rw [e] at h;contradiction
    | some j =>
      have f : i=j := by
        rcases Nat.le_total m r with l|l
        · exact Option.some.inj ((stays p l).symm.trans e)
        exact Option.some.inj (p.symm.trans (stays e l))
      rw [f,←e]
      exact h

theorem stable_count (z : Row) (r : Nat) : countAt (raised z) r=countAt z r := by
  have a : endTest (raised z)=endTest z := by
    funext i
    rw [endTest,endTest,raised,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega)]
  rw [countAt,countAt,a]

theorem outputs (l : i<4*block n) :
    let u := current n i
    let v := admit u
    let c := source (finite n) (2*i+1)
    let b := inserted n i
    Gives (incoming u) c.tape ∧ Gives (incoming v) b.tape ∧
    Gives (outgoing (step u)) (CTS.next c).tape ∧
    Gives (outgoing (step v)) (CTS.next b).tape ∧
    ∀r,countAt (step u) r=countAt (step v) r := by
  obtain ⟨r,a⟩ := post_count l
  obtain ⟨u,v,_,_,_⟩ := next_two l
  have p := incoming_dry (n:=n) (i:=2*i+1) (by omega)
  rw [opening_row] at p
  dsimp only
  rw [(one_more l).2.2.1,(one_more l).2.2.2,propagate l,next_row]
  refine ⟨p,incoming_edit l,known (r:=r) ?_,known (r:=r) ?_,fun _ => (stable_count _ _).symm⟩
  · rw [outgoing,a]
    simp [u,v]
  rw [outgoing,stable_count,a];rfl

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
