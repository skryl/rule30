import Rule30.DoubleTapeCascadeAlarmCode
import Rule30.DoubleTapeCascadeDock

/-! A fixed stationary detector for any raw signal at a known
eight-tick checkpoint. A single true guard is the only hypothesis
about the row. The event equivalence covers all physical times. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler
set_option Elab.async false

variable {x : Row} {j : Int} {n : Nat}

theorem mount.before (guard : frame x (8*n) (j+1)=true) (t : Nat) (early : t<time n) :
    ¬ detector.fires (run (mount x j n) t) := by
  let u := t/8
  let r := t%8
  have small : r<8 := by unfold r;omega
  have total : t=8*u+r := by unfold u r;omega
  have lo : cut n≤192-(t:Int) := by unfold cut;unfold time at early;omega
  have upper : 192-(t:Int)+15+2*r<line n u := by
    unfold line finish
    unfold time finish at early
    omega
  have low : 192-(t:Int)<line n u-16 := by
    unfold line finish
    unfold time finish at early
    omega
  rw [read]
  intro h
  have v := body h
  rw [total,add,←total] at v
  refine quietWindow small low upper ?_ v
  intro a l b
  by_cases e : u≤n
  · exact mount.waiting _ _ _ _ e a (by omega) (by omega)
  have g := (mount.live guard u (by omega) (by unfold time finish at early;omega)).2.2
  exact g _ (by omega) (by omega)

theorem mount.stage (guard : frame x (8*n) (j+1)=true) :
    Stage (frame (mount x j n) (time n)) (cut n) 0 ∧
    frame (mount x j n) (time n) (cut n+16)=frame x (8*n) j := by
  obtain ⟨e,g,w⟩ := mount.live guard (blocks n-1) (by unfold blocks;omega) (by omega)
  have t : 8*(blocks n-1)=time n := by unfold time finish blocks;omega
  have l : line n (blocks n-1)=cut n+16 := by unfold line cut finish blocks;omega
  rw [t,l] at e g w
  refine ⟨⟨?_,by rw [show cut n+17=cut n+16+1 by omega];exact g⟩,e⟩
  intro i hi
  have f := profile.word (cut n+16)
  rw [Int.add_sub_cancel] at f
  exact (w _ (by omega) (by omega)).trans (f _ hi)

theorem mount.fires (guard : frame x (8*n) (j+1)=true) :
    detector.fires (run (mount x j n) (time n)) ↔ frame x (8*n) j=true := by
  obtain ⟨s,e⟩ := mount.stage guard
  rw [read,show (192:Int)-time n=cut n by unfold time cut finish blocks;omega,
    trigger s,e]

theorem mount.bank (guard : frame x (8*n) (j+1)=true) (off : frame x (8*n) j=false) :
    Bank (run (mount x j n) (finish n)) 0 := by
  obtain ⟨a,b,_⟩ := mount.live guard (blocks n) (by unfold blocks;omega) (by omega)
  rw [frame,show line n (blocks n)+↑(8*blocks n:Nat)=200 by unfold line finish;omega,off] at a
  rw [frame,show line n (blocks n)+1+↑(8*blocks n:Nat)=201 by unfold line finish;omega] at b
  exact install (mount.stock x j n) a b

theorem mount.after (guard : frame x (8*n) (j+1)=true) (off : frame x (8*n) j=false)
    (t : Nat) (late : time n<t) : ¬detector.fires (run (mount x j n) t) := by
  by_cases done : finish n≤t
  · have a := silent (mount.bank guard off) (t-finish n)
    rwa [←run_add,Nat.add_sub_of_le done] at a
  let r := t-time n
  have total : t=time n+r := by unfold r;omega
  have a := intervening (mount.stage guard).1 r (by omega) (by unfold time at *;omega)
  rw [←add,←total,show cut n-r=192-(t:Int) by unfold cut;unfold time finish blocks at *;omega] at a
  rwa [read]

theorem mount.eventually (guard : frame x (8*n) (j+1)=true) :
    detector.eventually (mount x j n) ↔ frame x (8*n) j=true := by
  constructor
  · rintro ⟨t,hit⟩
    by_cases early : t<time n
    · exact (mount.before guard t early hit).elim
    by_cases eq : t=time n
    · subst t
      exact (mount.fires guard).mp hit
    cases v : frame x (8*n) j with
    | false => exact (mount.after guard v t (by omega) hit).elim
    | true => rfl
  exact fun on => ⟨time n,(mount.fires guard).mpr on⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
