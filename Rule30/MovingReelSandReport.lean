import Rule30.MovingReelSandStore

/-!
Local marker and carry on the same orbit as the full residual code.
The stationary detector starts immediately, including tick zero.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector fires)
open Rotor.Front.Pair.Compass.Queue.Flare (first)
open DoubleRelay.Bobbin.Weave (Stops)

variable {u v : Word} {a b : Bool} {z : Row}

theorem Stored.matches (h : Stored z (b::u) a) :
    let c := run z 11 6
    (tape (b::u) a)[port (b::u)]?=some (z 9) ∧ z 5=b ∧
    c=(z 9 && z 5) ∧
    (c=true → device.state (state (b::u) a) 2=(false,blank (dead u)) ∧ first z 20) ∧
    (c=false → device.state (state (b::u) a) 2=state u (run z 143 9) ∧
      Stored (run z 143) u (run z 143 9)) := by
  dsimp only
  rw [mark,h.carry,h.pins.1,h.pins.2,result]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro e
    rw [if_pos e]
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp e
    exact ⟨rfl,h.exit⟩
  intro e
  have g := h.next e
  rw [if_neg (by rw [e];decide),g.read.1]
  exact ⟨rfl,g⟩

theorem Stored.reports (h : Stored z u a) :
    detector.eventually z ↔ 2≤a.toNat+u.count true := by
  constructor
  · obtain ⟨x,s,n,p,rfl⟩ := h
    rintro ⟨t,q⟩
    exact p.verdict.mp ⟨Spark.clock n+t,by rw [run_add];exact q⟩
  induction u generalizing z a with
  | nil => intro e;cases a <;> contradiction
  | cons b u ih =>
    intro e
    by_cases c : (a && b)=false
    · have d : 2≤(a || b).toNat+u.count true := by
        rw [show (b::u).count true=u.count true+b.toNat by cases b <;> simp] at e
        have f : (a || b).toNat=a.toNat+b.toNat := by
          cases a <;> cases b <;> first | rfl | contradiction
        rw [f]
        omega
      obtain ⟨t,f⟩ := ih (h.next c) d
      exact ⟨143+t,by rw [run_add];exact f⟩
    have c' : (a && b)=true := by cases p : a && b <;> simp [p] at c ⊢
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp c'
    exact ⟨_,(fires _).mpr h.exit.1⟩

theorem Stored.sound (h : Stored z u a) :
    detector.eventually z ↔ Stops device.compile (state u a) :=
  h.reports.trans (outcome u a).symm

theorem correct (u : Word) :
    detector.eventually (code u) ↔ Halts CTS.next CTS.halted
      (CTS.initial (DoubleRelay.Bobbin.Weave.program device.compile) (loaded u)) :=
  (initial u).sound

theorem boot (u : Word) : run (Spark.seed u) 457=code u := by
  have e := flow (s:=0) (t:=Spark.clock 0) (n:=0) (Nat.zero_le _) (Nat.le_refl _) u
  rw [Nat.sub_zero] at e
  exact e

theorem hit (e : u.count true=1) (v : Word) :
    first (code (u++true::v)) (143*u.length+20) := by
  have h := Spark.hit e v
  rw [show 477+143*u.length=457+(143*u.length+20) by omega] at h
  rw [←boot]
  exact ⟨by rw [←run_add];exact h.1,fun i l=>by rw [←run_add];exact h.2 _ (by omega)⟩

theorem seen (e : u.count true=a.toNat) (v : Word) :
    let z := run (code (u++v)) (143*u.length)
    z 9=a ∧ Stored z v a ∧
    iterateSource CTS.next (start (u++v)) (time (u++v) u.length)=
      DoubleRelay.Bobbin.Weave.start device.compile (state v (z 9)) := by
  obtain ⟨s,g⟩ := Spark.reached e v
  have h : Stored (run (code (u++v)) (143*u.length)) v a :=
    ⟨_,_,_,g,by rw [←boot,←run_add,(Spark.dates _).1]⟩
  dsimp only
  rw [h.read.1]
  exact ⟨rfl,h,visited a e v⟩

theorem exterior (u : Word) (j : Int)
    (h : j<6-32*↑(Spark.clock u.length)-457 ∨ 5<j) :
    code u j=run Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.ether 457 j := by
  rcases h with h|h
  · rw [←boot]
    apply light_cone
    intro i l r
    exact Spark.exterior u _ (.inl (by omega))
  exact above u h

end Rule30.MovingReel.Sand
