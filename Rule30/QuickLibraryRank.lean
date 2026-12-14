import Rule30.QuickLibraryRankStartCause

/-!
The literal carry at the entrance opens onto an unbounded sequence of
changing receivers. Each receiver admits arbitrary lower data, including
a programmed pair to govern its own following comparison.
-/
namespace Rule30.Quick.Seven.Library.Rank.Start
open Braid Seal Courier

def date (n m : Nat) := (2*m+1)*2^(n-4)-1

theorem when_open (n m : Nat) (hn : 4≤n) :
    1152*(date n m+1)=(2*m+1)*periodAt n := by
  have h := Nat.mul_pos (by omega : 0<2*m+1) (Nat.two_pow_pos (n-4))
  rw [date,Nat.sub_add_cancel (by omega),periodAt,
    show (2:Nat)^n=2^4*2^(n-4) by rw [←Nat.pow_add,Nat.add_sub_of_le hn]]
  rw [show 1152=72*2^4 by decide]
  simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

variable {y : Row} {r : Int} {n : Nat} {p : Plan} {s : Keys}

theorem aligned_visit (y : Row) (n m : Nat) (hn : 4≤n) :
    cycle y (date n m+1)=Courier.visit y n (2*m+1) := by
  rw [cycle,when_open n m hn]
  rfl

theorem armed (g : Device base 5 r n p s) (e : Upper (r-1) y base) : Ready y false false := by
  have := g.endAt
  exact fun _ h => (e _ (by omega)).trans (original _ h)

theorem opens (g : Device base 5 r n p s) (e : Upper (r-1) y base) (m : Nat) :
    let h := date n m
    let f := cycle y (h+1)
    let a := front f 5 r
    admissionBit y h=true ∧ Probe f r ∧ Probe (reverse y h) 1 ∧
    (input a r p).1=true ∧
    saved a r p=Seal.flip (input a r p) ∧
    Pair (meeting y 5 r n p s m) r false (earlier y 5 r n p m) (later y 5 r n p m) := by
  intro h f a
  have top := g.endAt
  have deep := g.large
  have atLaunch : f=Courier.visit y n (2*m+1) := aligned_visit _ _ _ (by omega)
  have t : Rightmost base (Courier.visit y n (2*m+1)) r := by
    refine ⟨?_,fun i hi => (g.high e _ i hi).symm⟩
    unfold Courier.visit
    rw [Seal.above e _ _ (by omega)]
    exact (odd g.flip m).1
  have d : Rightmost base f r := by rw [atLaunch]; exact t
  have w := armed g e
  have start := w.lower h r (by omega) (fun i hi => (d.2 i hi).symm)
  refine ⟨start,probe d (by omega),(w.cut h start).2,?_,?_,g.meet e _⟩
  · unfold a
    rw [atLaunch]
    exact g.stop e m
  unfold a
  rw [atLaunch]
  exact ((g.runs y (prior e)).issue (2*m+1)).2.1

theorem send (g : Device base 5 r n p s) (e : Upper (r-1) y base)
    (c d : Bool) (k m : Nat) :
    let z := request y 5 r n p c d
    let v := round k m
    let h := date n v
    let w := launch z n v
    let u := earlier base 5 r n p 3
    let b := later base 5 r n p 3
    admissionBit z h=true ∧ Probe (cycle z (h+1)) r ∧
    Pair (meeting z 5 r n p s v) r false c d ∧
    (c≠u → First w 5 (r-1)) ∧ (c=u → d≠b → First w 5 (r-2)) ∧
    (c=u → d=b → Upper (r-3) w base) := by
  have h := g.program e c d
  have v := opens g h.1 (round k m)
  exact ⟨v.1,v.2.1,(h.2.2.2 k m).2.2,g.programmed e c d k m⟩

theorem unbounded (width : Nat) :
    ∃ (n : Nat) (r : Int) (p : Plan) (s : Keys),
      r< -↑width ∧ Device base 5 r n p s ∧
      ∀ m, let h := date n m
        admissionBit base h=true ∧ Probe (cycle base (h+1)) r ∧ Probe (reverse base h) 1 ∧
        Pair (meeting base 5 r n p s m) r false
          (earlier base 5 r n p m) (later base 5 r n p m) := by
  let N := width+1478
  obtain ⟨s,g⟩ := device aligned true true true (n:=N) (by unfold N; omega)
  have z : marker base 5 N< -↑width := by
    have := (location (Courier.patch aligned true true true) N).2.1
    unfold base N at *
    omega
  refine ⟨N,_,_,s,z,g,fun m => ?_⟩
  obtain ⟨a,b,c,_,_,w⟩ := opens g (y:=base) (fun _ _ => rfl) m
  exact ⟨a,b,c,w⟩

end Rule30.Quick.Seven.Library.Rank.Start
