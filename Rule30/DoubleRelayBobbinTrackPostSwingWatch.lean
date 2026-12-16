import Rule30.DoubleRelayBobbinTrackPostSwing

/-! Silence at every tick before the marker arrives and forever on the east branch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Swing
open Quick.Seven.Library
open Quick.Seven.Library.Steer (Present wall run_wall)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {x : Row} {i j w : Int}

theorem drift (j i : Int) (t : Nat) :
    run (wall j) (t+11) i = run (wall j) t (i-1) := by
  rw [run_wall,run_wall]
  unfold wall Steer.base
  congr 2
  omega

theorem before (h : ∀ y<w, x y=wall j y) {t : Nat} (l : i+↑t+11<w) :
    ¬alarm x i t := by
  have eq (s : Nat) (y : Int) (hy : y+↑s<w) : run x s y = run (wall j) s y :=
    light_cone (fun k _ _ => h k (by omega))
  unfold alarm
  rw [eq (t+11) i (by omega),eq t (i-1) (by omega),
    eq (t+11) (i-1) (by omega),eq t (i-2) (by omega),drift,drift,
    show i-1-1=i-2 by omega]
  simp

theorem stable (h : Present x j true) (l : i+10<j) (t : Nat) :
    run x t i=run (wall j) t i := by
  have a : Present (run x (11*(t/11))) (j+1*↑(t/11:Nat)) true := h.repeat (t/11)
  rw [show t=11*(t/11)+t%11 by omega,run_add,a.shield _ _ (by omega),run_wall]
  unfold wall Steer.base
  congr 2
  omega

theorem quiet (h : Present x j true) (l : i+10<j) (t : Nat) : ¬alarm x i t := by
  unfold alarm
  rw [stable h l,stable h (i:=i-1) (by omega),stable h (i:=i-1) (by omega),
    stable h (i:=i-2) (by omega),drift,drift,show i-1-1=i-2 by omega]
  simp

theorem silent {s : Nat} {a : Int} (h : ∀ y<w, x y=wall a y)
    (q : Present (run x s) j true) (l : i+10<j) (u : i+↑s+10<w) (t : Nat) :
    ¬alarm x i t := by
  by_cases e : t<s
  · exact before h (by omega)
  rw [show t=s+(t-s) by omega,←shift]
  exact quiet q l _

theorem late {s : Nat} (h : Present (run x s) j false) (i : Int) (cut : Nat) :
    ∃ t≥cut, alarm x i t := by
  obtain ⟨t,lo,a⟩ := recurring h i (cut-s)
  exact ⟨s+t,by omega,(shift _ _ _ _).mp a⟩

/-- One of two fixed comparisons suffices on the entire tail. This choice
can depend on the orbit. The four-read test needs no such choice. -/
theorem onePair (h : Present x j false) (i : Int) :
    ∃ y, (y=i ∨ y=i-1) ∧ ∀ cut : Nat, ∃ t≥cut, run x (t+11) y ≠ run x t (y-1) := by
  by_cases e : ∀ cut : Nat, ∃ t≥cut, run x (t+11) i ≠ run x t (i-1)
  · exact ⟨i,.inl rfl,e⟩
  obtain ⟨c,no⟩ := Classical.not_forall.mp e
  refine ⟨i-1,.inr rfl,fun cut => ?_⟩
  obtain ⟨t,lo,a|a⟩ := recurring h i (cut+c)
  · exact False.elim (no ⟨t,by omega,a⟩)
  · rw [show i-1-1=i-2 by omega]
    exact ⟨t,by omega,a⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Swing
