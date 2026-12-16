import Rule30.TagRelayApexRescueSignal
import Rule30.TagRelayApexSustainReceive

/-! Apply the two-site detector to any direct loop, including those
where a full clear changes the future control path. -/
namespace Rule30.TagRelay.Apex.Feedback.Loop
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Sustain (arriving Faults)
open Guardian (Mode)

variable (L : Loop) {x : Row} {i : Nibble}

theorem timing (g : L.Prepared x i) (e : Faults) (n t : Nat) (u : t<L.visit) :
    Rescue.clock 5 (L.trial x e) (L.visit*n+t) ↔ t=0 := by
  have q := L.ok
  apply Rescue.aligned (d:=2161+9*distance L.k)
    (i:=arriving (L.state e i n) (e n)) (e:=decide (e n=.nick))
    (by unfold Beacon.Long.length distance;omega) (by unfold distance;omega)
    (by unfold visit period distance;omega) _ _ u
  · exact fun _ l => L.column g e n l
  rw [←Nat.mul_succ]
  exact Rescue.quiet (i:=arriving (L.state e i (n+1)) (e (n+1)))
    (e:=decide (e (n+1)=.nick)) (d:=2161+9*distance L.k)
    (fun _ l => L.column g e (n+1) l) (by omega)

theorem secondary (g : L.Prepared x i) (e : Faults) (n : Nat) :
    L.trial x e (L.visit*n+2075) (-871)=false ↔ L.state e i n=5 ∧ e n≠.nick := by
  rw [show 2075=2066+9 by decide,L.after _ _ _ (by unfold Loss.remaining;omega)]
  exact Rescue.wire (r:=reader) (y:=L.finish.west (carry L.k L.tape))
    (L.launch (L.boundary g e n)) (far L.k) _

theorem primary (g : L.Prepared x i) (e : Faults) (n : Nat) :
    (L.trial x e (L.visit*n+2104) sensor=false ↔ L.state e i n=5 ∧ e n=.nick) ∧
    (L.trial x e (L.visit*n+2115) sensor=true ↔ L.state e i n=5 ∧ e n=.pass) := by
  rw [L.column g e n (by omega),L.column g e n (by omega)]
  exact ⟨Rescue.nick_iff _ _,Rescue.pass_iff _ _⟩

theorem timed (g : L.Prepared x i) (e : Faults) (n t : Nat) (u : t<L.visit) :
    Rescue.signal 5 (L.trial x e) (L.visit*n+t) ↔ t=0 ∧ L.state e i n=5 :=
  Rescue.report (L.timing g e n t u) (L.secondary g e n) (L.primary g e n).1

theorem status (g : L.Prepared x i) (e : Faults) (n t : Nat) (u : t<L.visit) (b : Mode) :
    Rescue.classify 5 (L.trial x e) (L.visit*n+t) b ↔
      t=0 ∧ L.state e i n=5 ∧ e n=b :=
  Rescue.diagnosis (L.timing g e n t u) (L.secondary g e n)
    (L.primary g e n).1 (L.primary g e n).2 b

theorem rescued (g : L.Prepared x i) (e : Faults) (t : Nat) :
    Rescue.signal 5 (L.trial x e) t ↔ ∃n,t=L.visit*n ∧ L.state e i n=5 := by
  have v : 0<L.visit := by have := L.long;omega
  constructor
  · intro p
    have b := Nat.div_add_mod t L.visit
    have a := (L.timed g e (t/L.visit) (t%L.visit) (Nat.mod_lt _ v)).mp (by rwa [b])
    rw [a.1,Nat.add_zero] at b
    exact ⟨_,b.symm,a.2⟩
  rintro ⟨n,rfl,a⟩
  exact (L.timed g e n 0 v).mpr ⟨rfl,a⟩

theorem diagnosed (g : L.Prepared x i) (e : Faults) (t : Nat) (b : Mode) :
    Rescue.classify 5 (L.trial x e) t b ↔
      ∃n,t=L.visit*n ∧ L.state e i n=5 ∧ e n=b := by
  have v : 0<L.visit := by have := L.long;omega
  constructor
  · intro p
    have w := Nat.div_add_mod t L.visit
    have a := (L.status g e (t/L.visit) (t%L.visit) (Nat.mod_lt _ v) b).mp (by rwa [w])
    rw [a.1,Nat.add_zero] at w
    exact ⟨_,w.symm,a.2⟩
  rintro ⟨n,rfl,a,d⟩
  exact (L.status g e n 0 v b).mpr ⟨rfl,a,d⟩

end Rule30.TagRelay.Apex.Feedback.Loop

namespace Rule30.TagRelay.Apex.Sustain.Loop
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Guardian (Mode)

variable (L : Loop) {x : Row} {i : Nibble}

theorem rescued (g : L.Prepared x i) (e : Faults) (t : Nat) :
    Rescue.signal 5 (L.trial x e) t ↔ ∃n,t=L.visit*n ∧ L.position i n=5 := by
  simpa only [L.independent] using L.core.rescued g e t

theorem diagnosed (g : L.Prepared x i) (e : Faults) (t : Nat) (b : Mode) :
    Rescue.classify 5 (L.trial x e) t b ↔
      ∃n,t=L.visit*n ∧ L.position i n=5 ∧ e n=b := by
  simpa only [L.independent] using L.core.diagnosed g e t b

end Rule30.TagRelay.Apex.Sustain.Loop
