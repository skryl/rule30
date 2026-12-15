import Rule30.DoubleTapeStationGuard
import Rule30.DoubleTapeCascadeAlarmCode

/-! Silence throughout the finite guarded receiver. The zero train
excludes a sixteen-bit fragment of the detector at every offset.
Near the packet and between the packet and the first stationary
checkpoint we use the stock signature and one forced bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
open Ruler Receiver.Wave.Dispatch Routing.Op Two.Feedback.Five
open Direction.Cascade (profile)
set_option Elab.async false

variable {x y : Row} {p q u : Bool} {s : Script} {t n : Nat}

theorem Hit.quiet (h : Hit x y p q u) (future : ∃ w, Drive (run x 303) w) (lt : t<303) :
    ¬alarm.fires (run x t) := by
  by_cases e : t≤151
  · exact h.early e
  intro a
  obtain ⟨_,v⟩ := future
  rw [show 303=t+(303-t) by omega,run_add] at v
  obtain ⟨d,m⟩ := alarm.hit.mp a
  exact Bool.false_ne_true (d.separate m (by omega) (by omega) v).2.symm

theorem Hit.before (h : Hit (run x t) y p q u) (pos : 0<t) (lt : t<101) :
    ¬alarm.fires x := by
  intro a
  obtain ⟨d,m⟩ := alarm.hit.mp a
  have e := prefixGap (by omega : t≤151) (d.prefix m t (by omega))
    (fun i lo hi => h.plain i lo (by omega))
  omega

theorem excluded : Direction.Cascade.Alarm.Window.Excludes 7070 := by decide +kernel

theorem key (a : alarm.fires x) : Fits x (-30) 16 7070 := by
  have h (i : Fin 16) : card true (-30+i.val)=(7070:Nat).testBit i.val :=
    by decide +revert +kernel
  intro i hi
  exact ((alarm.hit.mp a).1 _ (by omega) (by omega)).trans (h ⟨i,hi⟩)

/-- A section of the all-zero profile, independent of the later receiver. -/
def Strip (x : Row) (n : Nat) :=
  ∀ i : Int, -16*↑n≤i → i<0 → x i=Direction.Cascade.profile 0 i

theorem Strip.ofPad (a : LeftEq x (Loop.pad n y)) : Strip x n := by
  intro i lo hi
  have u := (Loop.load.full a).1 (i+16*n).toNat (by omega)
  rw [Loop.material,Rule30.Plan.Packed.pack_bit,decide_eq_true (by omega),Bool.true_and,
      show -↑(2*(8*n):Nat)+↑(i+16*n).toNat=i by omega,
      show -16*(n:Int)+↑(i+16*n).toNat=i by omega] at u
  exact u

theorem Strip.track (h : Strip x n) (v : Nat) (i : Int) (lo : -16*↑n≤i)
    (hi : i< -16*↑v) :
    frame x (8*v) i=Direction.Cascade.profile (-16*↑v) i := by
  induction v generalizing i with
  | zero => simp only [Int.natCast_zero,Int.mul_zero,Nat.mul_zero,Ruler.origin] at hi ⊢
            exact h i lo hi
  | succ v ih =>
    rw [Nat.mul_succ,add,
      show -16*↑(v+1:Nat)= -16*(v:Int)-16 by omega,←profile.advance _ _ (by omega)]
    exact light_cone (fun _ _ _ => ih _ (by omega) (by omega))

theorem Strip.quiet (h : Strip x n) (lt : t+30≤8*n)
    {w : Nat} (e : Direction.Cascade.Alarm.Window.Excludes w) :
    ¬ Fits (run (focus x n) t) (-30) 16 w := by
  intro a
  let i : Int := -30-8*n-↑t
  apply Direction.Cascade.Alarm.Window.quiet e (x:=frame x (8*(t/8))) (i:=i)
    (j:=-16*↑(t/8:Nat)) (r:=t%8) (by omega)
    (by unfold i;omega) (by unfold i;omega) (fun _ _ _ =>
      h.track _ _ (by unfold i at *;omega) (by unfold i at *;omega))
  intro j hi
  rw [←add,show 8*(t/8)+t%8=t by omega,←a _ hi]
  rw [focus,show run (shift x (-↑(8*n:Nat))) t (-30+↑j)=
    frame (shift x (-↑(8*n:Nat))) t (-30+↑j-↑t) by rw [frame,Int.sub_add_cancel],
    move,shift]
  congr 1
  unfold i
  omega

theorem Wired.profile (h : Wired x n p y) (i : Int) (lo : -16*↑n≤i) (hi : i<0) :
    x i=Direction.Cascade.profile 0 i :=
  Strip.ofPad (y:=feed p y) h.1 i lo hi

theorem Wired.track (h : Wired x n p y) (v : Nat) (i : Int) (lo : -16*↑n≤i)
    (hi : i< -16*↑v) :
    frame x (8*v) i=Direction.Cascade.profile (-16*↑v) i :=
  Strip.track h.profile v i lo hi

theorem Wired.pad (h : Wired x n p y) (lt : t<8*n) :
    ¬alarm.fires (run (focus x n) t) := by
  by_cases last : 8*n<t+30
  · obtain ⟨_,a⟩ := h.hit
    rw [show 8*n=t+(8*n-t) by omega,run_add] at a
    exact a.before (by omega) (by omega)
  exact fun a => Strip.quiet h.profile (by omega : t+30≤8*n) excluded (key a)

theorem Ready.quiet (h : Ready x n p s) (lt : t<wait n) :
    ¬alarm.fires (run (focus x n) t) := by
  by_cases early : t<8*n
  · exact h.pad early
  obtain ⟨_,a⟩ := h.hit
  rw [show t=8*n+(t-8*n) by omega,run_add]
  exact a.quiet ⟨_,a.live.drive⟩ (by unfold wait at lt;omega)

theorem Ready.detect (h : Ready x n p s) (t : Nat) :
    alarm.fires (run (focus x n) t) ↔
    ∃ k, t=wait n+303*k ∧ s k=true ∧ state s (act p (x 0)) k=false := by
  by_cases early : t<wait n
  · exact iff_of_false (h.quiet early) (by rintro ⟨_,_,_⟩;omega)
  rw [show t=wait n+(t-wait n) by omega,run_add,h.live.detect]
  exact exists_congr (fun _ => and_congr (by omega) Iff.rfl)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
