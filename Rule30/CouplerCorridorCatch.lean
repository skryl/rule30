import Rule30.CouplerCorridorCheck

/-! Four ticks after the profile a complete receiver is present.
On the low arm its first double low is on visit two. On the high
arm a permanent shield appears after twenty ticks. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

theorem slice (x : Row) (a : Int) (n m : Nat) :
    word x a (n+m)/2^n=word x (a+↑n) m := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,Nat.pow_succ',←Nat.div_div_eq_div_mul,
      Center.Reverse.tail,ih,show a+1+↑n=a+↑(n+1:Nat) by omega]

theorem station (h : Ready x a false) : Port.Rest (run x 4) a := by
  obtain ⟨w,v⟩ := h.tracks low (by decide : 4≤35) (by decide)
  refine ⟨w.phase (by decide),?_⟩
  rw [←Port.shrink _ _ (wide false 4) _ (by decide)]
  exact beq_iff_eq.mp (List.all_eq_true.mp begins _ v)

theorem doubleLow (h : Ready x a false) : Port.firstDouble (run x 4) a 2 := by
  constructor
  · have v := (List.all_eq_true.mp double _
      (h.tracks low (by decide : 35≤35) (by decide)).2)
    rw [Bool.and_eq_true] at v
    rw [Bool.not_eq_true',Bool.not_eq_true',word_bit _ _ (by decide),
      word_bit _ _ (by decide)] at v
    rw [Port.doubleLow,←run_add]
    exact v
  intro i l e
  have v := e.1
  rw [←run_add] at v
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · have w := List.all_eq_true.mp blocked.1 _ (h.tracks low (by decide : 13≤35) (by decide)).2
    rw [word_bit _ _ (by decide)] at w
    exact Bool.false_ne_true (v.symm.trans w)
  have w := List.all_eq_true.mp blocked.2 _ (h.tracks low (by decide : 24≤35) (by decide)).2
  rw [word_bit _ _ (by decide)] at w
  exact Bool.false_ne_true (v.symm.trans w)

theorem highGuard (h : Ready x (site n) true) :
    Rounds.Protected (run x 20) (n+2) 10 := by
  obtain ⟨p,v⟩ := h.tracks high (by decide : 20≤20) (by decide)
  have g := (List.all_eq_true.mp secured _ v)
  rw [Bool.and_eq_true] at g
  have l := beq_iff_eq.mp g.1
  have r := g.2
  change word (run x 20) (site n) 32%2^23=word bit (ph 20) 23 at l
  rw [Port.shrink _ _ _ _ (by decide)] at l
  change (shield 10).testBit (word (run x 20) (site n) (23+9)/2^23)=true at r
  rw [slice,show site n+↑(23:Nat)=gate (n+2) by unfold site gate;omega] at r
  refine ⟨?_,r⟩
  intro i e
  have a : i<site n+23 := by unfold site gate at *;omega
  have w : run x 20 i=bit (ph 20+(i-site n)) := by
    by_cases u : i<site n
    · exact p i u
    let j := (i-site n).toNat
    have f : j<23 := by unfold j;omega
    have k := congrArg (fun v : Nat => v.testBit j) l
    dsimp only at k
    rw [word_bit _ _ f,word_bit _ _ f,
      show site n+↑j=i by unfold j;omega,show (↑j:Int)=i-site n by unfold j;omega] at k
    exact k
  rw [w]
  exact Flare.same (by unfold ph site gate;omega)

theorem caught (h : Ready x (site n) false) : first x (66+26*n) := by
  have a : first (run x 4) (11*2+40+26*n) :=
    ((station h).time _).mpr ⟨2,doubleLow h,rfl⟩
  rw [show 66+26*n=4+(11*2+40+26*n) by omega]
  exact first.shift a (fun i l =>
    (h.tracks low (by omega : i≤35) (by decide)).1.quiet
      (by unfold site;omega) (by unfold ph site;omega))

theorem noSignal (h : Ready x (site n) true) : ¬rings x := by
  rintro ⟨t,f⟩
  by_cases l : t≤20
  · exact (h.tracks high l (by decide)).1.quiet
      (by unfold site;omega) (by unfold ph site;omega) f
  have v := Rounds.persist (highGuard h) (t-20)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact v.1.quiet (by unfold gate;omega) (by unfold gate;omega) f

end Rule30.Coupler.Corridor.Terminal
