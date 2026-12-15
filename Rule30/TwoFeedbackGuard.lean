import Rule30.TwoFeedbackPad

/-!
A clock suffix can protect the stationary detector for an arbitrary
number of 13-tick turns. The hypotheses concern the left tape only.
The guard survives an edit at any site right of the tested strip's
remaining backward cone.
-/
namespace Rule30.Two.Feedback.Guard
open Recurrent Recurrent.Line Wall Routing.Op Packet Plan.Packed

def first (n d : Nat) : Int := -6*↑(n+d)-64-13*n

def check (r : Row) (n d : Nat) :=
  let w := pack (fun i => r (first n d+i)) (64+26*n)
  Pad.scan w (13*n)

structure Clear (r : Row) (n d : Nat) : Prop where
  room : 7*n≤6*d
  absent : ∀ t≤13*n, ¬Seen (run r t) (-6*↑(n+d))

variable {r x : Row} {n d : Nat}

theorem checked (u : 7*n≤6*d) (v : check r n d=true) : Clear r n d := by
  refine ⟨u,?_⟩
  intro t l s
  let w := pack (fun i => r (first n d+i)) (64+26*n)
  have f : Has r (first n d) (64+26*n) w := by
    intro i hi
    simp [w,pack_bit,hi]
  have g := f.after (m:=64+(13*n-t)) t (by omega)
  have z := Pad.scan_at (z:=w) v t l
  have y : agree 64 (evolve w t >>> (13*n-t)) 0xaaaaaaaaaaaaaaaa=true := by
    apply Wall.agrees
    intro i hi
    have a : ∀ k : Fin 64, Nat.testBit 0xaaaaaaaaaaaaaaaa k.val=stripe k.val := by decide +kernel
    rw [Nat.testBit_shiftRight,g _ (by omega),s _ (by unfold first;omega) (by unfold first;omega),
      a ⟨i,hi⟩]
    change stripe _=stripe i
    unfold stripe first
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  simp [z] at y

theorem far {v : Row} (p : Pins r (19*n+19*d) v) (h : Tail v n)
    (l : 6≤d) (u : 12245*n≤6*d) : Clear r n d := by
  refine ⟨by omega,?_⟩
  intro t e f
  apply Wall.quiet (fixed_clock (n+d)) (show t<13*(n+d) by omega)
  intro i lo hi
  rw [← f i lo hi]
  apply light_cone
  intro j jl ju
  rw [p _ (by omega) (by omega),h _ (by omega)]

theorem Clear.other (a : Clear r n d) (h : LeftEq x r) : Clear x n d := by
  refine ⟨a.room,?_⟩
  intro t e f
  apply a.absent t e
  intro i lo hi
  rw [← f i lo hi]
  apply light_cone
  intro j _ u
  have v := a.room
  exact (h _ (by omega)).symm

private theorem quiet {t : Nat} (g : ¬Seen (run x t) (-6*↑(n+d))) :
    ¬detector.fires (run (place x (n+d)) t) := by
  intro f
  apply g
  intro i lo hi
  let m : Int := 6*↑(n+d)
  have p := seen f (i+m) (by unfold m;omega) (by unfold m;omega)
  unfold place at p
  rw [translate,show i+m-6*↑(n+d)=i by unfold m;omega] at p
  rw [p]
  unfold stripe m
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

theorem Clear.silent (a : Clear r n d) (h : LeftEq x r) {t : Nat} (l : t≤13*n) :
    ¬detector.fires (run (place x (n+d)) t) := quiet ((a.other h).absent t l)

theorem Clear.edited (a : Clear r n d) (h : LeftEq x r) {v : Row} {t m : Nat}
    (l : m+t≤13*n) (u : ∀ i< -(m:Int), v i=run x m i) :
    ¬detector.fires (run (place v (n+d)) t) := by
  apply quiet
  intro f
  apply (a.other h).absent _ l
  intro i lo hi
  rw [run_add,← f i lo hi]
  apply light_cone
  intro j _ e
  have g := a.room
  exact (u _ (by omega)).symm

end Rule30.Two.Feedback.Guard
