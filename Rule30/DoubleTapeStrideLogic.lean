import Rule30.DoubleTapeStrideEcho

/-! A directly observable nonlinear reflection at small as well as
large gaps. These four trials use the same initial stock. Neither of
the two input switches modifies any other site. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def trial (x : Row) (p q : Bool) : Row :=
  let y := if q then x else stock 0
  if p then drive y else y

def code (p q : Bool) (i : Int) :=
  (stock 0 i ^^ (p && patch i)) ^^ (q && decide (i= -2))

def bits (p q : Bool) (a : Nat) :=
  pack (fun i => code p q (-↑a+i)) a

def reset (y : Row) (a t : Nat) :=
  let w := pack (fun i => y (-↑a+i)) (a+2*t)
  a-6≤Quick.clear w (a+2*t) t ∧ LowEq (evolve w t) w (a-6)

instance (y : Row) (a t : Nat) : Decidable (reset y a t) := by
  unfold reset;dsimp only;infer_instance

theorem back {y : Row} {a t : Nat} (high : ∀ j≥ -6, y j=stock 0 j)
    (e : reset y a t) (period : t%101=0) :
    Returns y (-↑a) t := by
  let w := pack (fun i => y (-↑a+i)) (a+2*t)
  have f : Fits y (-↑a) (a+2*t) w := by
    intro i hi
    unfold w
    rw [pack_bit,decide_eq_true hi,Bool.true_and]
  intro i lo
  by_cases hi : -6≤i
  · rw [same high _ _ hi,high _ hi,phase,stock,stock]
    exact bit.same (by omega)
  have u := (Quick.reveal f t (i+a).toNat (Nat.lt_of_lt_of_le (by omega) e.1)).trans
    ((e.2.read _ (by omega)).trans (f _ (by omega)).symm)
  rwa [show -↑a+↑(i+a).toNat=i by omega] at u

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem periods : reset pulse 10 202 ∧ reset pulse 11 404 ∧ reset pulse 15 808 := by decide +kernel

theorem pulse.short (n : Nat) : Returns pulse (-10) (time n) := by
  have e := (back pulse.high periods.1 (by decide)).repeatAt (5*n) 0
  rwa [Nat.add_zero,Ruler.origin,show 202*(5*n)=time n by unfold time;omega] at e

theorem pulse.double (n : Nat) : Returns pulse (-11) (time (2*n)) := by
  have e := (back pulse.high periods.2.1 (by decide)).repeatAt (5*n) 0
  rwa [Nat.add_zero,Ruler.origin,show 404*(5*n)=time (2*n) by unfold time;omega] at e

theorem pulse.quad (n : Nat) : Returns pulse (-15) (time (4*n)) := by
  have e := (back pulse.high periods.2.2 (by decide)).repeatAt (5*n) 0
  rwa [Nat.add_zero,Ruler.origin,show 808*(5*n)=time (4*n) by unfold time;omega] at e

variable {x : Row} {n a : Nat}

private theorem fixed (n : Nat) (i : Int) : stock (time n) i=stock 0 i := by
  unfold stock
  exact bit.same (by unfold time;omega)

theorem Flight.word (h : Flight x n) (ret : Returns pulse (-↑a) (time n))
    (p q : Bool) : Fits (frame (trial x p q) (time n)) (-↑a) a (bits p q a) := by
  intro j lt
  rw [bits,pack_bit,decide_eq_true lt,Bool.true_and]
  let i : Int := -↑a+↑j
  change frame (trial x p q) (time n) i=code p q i
  have lo : -↑a≤i := by unfold i;omega
  have hi : i<0 := by unfold i;omega
  have marker : frame x (time n) i=(stock 0 i ^^ decide (i= -2)) := by
    by_cases low : i< -5
    · rw [h.early _ (Nat.le_refl _) _ low,fixed,decide_eq_false (by omega),Bool.xor_false]
    have v := h.arrive.1.2.1.1 (i+5).toNat (by change _<5;omega)
    rw [show (-5:Int)+↑(i+5).toNat=i by omega] at v
    have e (z : Fin 5) : Form.right.word.testBit z.val=
        (stock 0 (-5+z.val) ^^ decide (-5+(z.val:Int)= -2)) := by decide +revert +kernel
    have f := v.trans (e ⟨(i+5).toNat,by omega⟩)
    dsimp only at f
    rwa [show (-5:Int)+↑(i+5).toNat=i by omega] at f
  cases p <;> cases q
  · change frame (stock 0) (time n) i=_
    rw [phase,Nat.zero_add,fixed];simp [code]
  · change frame x (time n) i=_
    rw [marker];simp [code]
  · change frame pulse (time n) i=_
    rw [ret _ lo];simp [code,pulse]
  change frame (drive x) (time n) i=_
  by_cases low : i< -6
  · rw [h.separate _ (Nat.le_refl _) _ low,ret _ lo]
    simp [code,pulse,show i≠ -2 by omega]
  rw [drive.high _ _ _ (by omega),marker];simp [code,patch.high _ (by omega : -6≤i)]

private def Hit (a t r : Nat) (p q result : Bool) :=
  r<Quick.clear (bits p q a) a t ∧ (evolve (bits p q a) t).testBit r=result

private instance (a t r : Nat) (p q result : Bool) : Decidable (Hit a t r p q result) := by
  unfold Hit;infer_instance

private theorem events (p q : Bool) :
    Hit 10 4 2 p q (!p || q) ∧ Hit 10 5 0 p q (p && !q) ∧
    Hit 11 7 0 p q (!(p && q)) ∧ Hit 15 7 1 p q (p && q) := by
  decide +revert +kernel

private theorem observe {p q b : Bool} {t r : Nat} {j : Int}
    (h : Flight x n) (ret : Returns pulse (-↑a) (time n))
    (test : Hit a t r p q b) (site : j= -↑a+↑r+↑(time n+t:Nat)) :
    run (trial x p q) (time n+t) j=b := by
  have u := (Quick.reveal (h.word ret p q) t r test.1).trans test.2
  rwa [←add,frame,←site] at u

theorem Flight.turn (h : Flight x n) (p q : Bool) :
    run (trial x p q) (time n+4) (time n-4)=(!p || q) ∧
    run (trial x p q) (time n+5) (time n-5)=(p && !q) :=
  ⟨observe (a:=10) h (pulse.short n) (events p q).1 (by omega),
    observe (a:=10) h (pulse.short n) (events p q).2.1 (by omega)⟩

theorem Flight.nand (h : Flight x (2*n)) (p q : Bool) :
    run (trial x p q) (time (2*n)+7) (time (2*n)-4)=(!(p && q)) :=
  observe (a:=11) h (pulse.double n) (events p q).2.2.1 (by omega)

theorem Flight.both (h : Flight x (4*n)) (p q : Bool) :
    run (trial x p q) (time (4*n)+7) (time (4*n)-7)=(p && q) ∧
    run (trial x p q) (time (4*n)+7) (time (4*n)-4)=(!(p && q)) := by
  refine ⟨observe (a:=15) h (pulse.quad n) (events p q).2.2.2 (by omega),?_⟩
  rw [show 4*n=2*(2*n) by omega] at h ⊢
  exact h.nand p q

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
