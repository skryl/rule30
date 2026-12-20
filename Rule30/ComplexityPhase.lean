import Rule30.BobbinRelayRailProfileRelease
import Rule30.ComplexityThree

/-!
A whole-pulse wiring condition forces a matching whole-pulse duration.
This excludes the simplest layout for the 292-tick trigger. It does not
exclude a different packing or a phase-adjusted component.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {i j : Nat}
open Rail Profile Fifteen.Branch.Pick.Short.Growth

namespace Trigger

def point : Tape := fun k => decide (k=0)

theorem front (p : Trace) :
    fillTrace p point (2*p.length)=true ∧
    ∀i, 2*p.length<i → fillTrace p point i=false := by
  induction p with
  | nil =>
    constructor
    · rfl
    intro i l
    exact decide_eq_false (by omega : i≠0)
  | cons a p ih =>
    rw [List.length_cons,Nat.mul_succ,fillTrace]
    constructor
    · rw [fill,push,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro i h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm 2,fill,push,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem depth {p q : Trace} (e : fillTrace p point=fillTrace q point) :
    p.length=q.length := by
  have u := front p
  have v := front q
  rw [e] at u
  rcases Nat.lt_trichotomy p.length q.length with l|l|l
  · exact False.elim (by have := u.2 _ (show 2*p.length<2*q.length by omega);rw [v.1] at this; contradiction)
  · exact l
  have := v.2 _ (show 2*q.length<2*p.length by omega)
  rw [u.1] at this
  contradiction

theorem duration (g : Trigger n) (pos : 0<n) (k : Nat)
    (e : ∀s,drop (g.pack s) g.width=reserve k s) :
    g.ticks=12*k := by
  let s := fillTrace (stack k) point
  obtain ⟨u,t⟩ := Machine.Fixed.start 0 false (g.pack s)
  have h := (g.works (by decide) (by omega) u t).2
  rw [Repeat.before,Rec.split,t,e,reserve,Repeat.unpacked] at h
  have r := depth h
  rw [Rail.Profile.size,stack,train_size] at r
  exact r

theorem Layout.duration {g : Trigger n} {budget : Nat} (l : Layout g budget)
    (pos : 0<n) (b : 0<budget) : g.ticks=12*l.pulses 0 := by
  apply g.duration pos
  intro s
  have u : g.pack s=l.tile 0 (reserve (l.pulses 0) s) := l.align 0 b s
  rw [u,(l.fixed 0 b).endAt]

theorem no_first_layout {budget : Nat} (b : 0<budget) :
    ¬ Nonempty (Layout Pair.Prime.Weight.Six.trigger budget) := by
  rintro ⟨l⟩
  have t := l.duration (by decide) b
  change 292=12*l.pulses 0 at t
  omega

end Trigger
end Rule30.Complexity.Sweep
