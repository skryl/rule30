import Rule30.DoubleRelayBypassSchedule

/-!
On the fixed Ruler sequence, one selector controls the rate of
the return transfer and the number of subsequent common tests.
The two paths return at opposite ends of an arbitrary group count k
and disagree on eventual stationary detection.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (gap slots span parity result Prefix)
open RelayRuler (extent padding)
open Choice.Index (tag)
open Choice (center)
open Feedback.Wall

variable {k a i b : Nat}

theorem isolated (d : Nat) (g : Bool) (j : Int) :
    switched 0 d g true j≠switched 0 d g false j ↔
      j=center (2*d) (padding 0 d)+72 := by
  rw [switched,switched,RelayRuler.isolated,show gap 0 d=d by simp [gap]]

theorem fork (p : 0<k) (a : Nat) (g e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b) :
    let d := groups k a
    let z := switched 0 d g e
    let c := center (2*d) (padding 0 d)
    current z b=some ⟨.branch,2*d,0⟩ ∧ z (c+72)=e ∧ z (c+74)=false ∧
    (∀ t, detector.fires (run z t) ↔ 4+t=Choice.time (2*d) (padding 0 d) ∧
      e=(!parity k)) := by
  have l := bigger k a
  have v := comparison 0 (groups k a) g e (by rw [residual];omega) hb
  dsimp only at v ⊢
  rw [residual,bit p,digit p,Bool.xor_self,Bool.false_xor,branch,RelayRate.value,
    config,if_neg (by decide),if_neg (by decide)] at v
  refine ⟨v.1,v.2.1,v.2.2.1,?_⟩
  intro t
  rw [v.2.2.2 t]
  exact and_congr Iff.rfl (by cases parity k <;> cases e <;> decide)

def chosen (w : Nat) (e : Bool) : Config PC :=
  if e then ⟨.single,0,w⟩ else ⟨.collect false,2*w,0⟩

theorem split (p : 0<k) (l : i<a) (g e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b) :
    let d := groups k a
    let w := groups k i
    let z := run (switched 0 d g e) (wait d (2*w))
    let c := center (2*w) (padding 0 d)
    current z b=some (chosen w e) ∧ View (chosen w e) z ∧
    current (run z 4) b=(if e then none else some ⟨.branch,2*w,0⟩) ∧
    run z 4 (c+72)=e ∧ run z 4 (c+74)=e := by
  have v := visit 0 (groups k a) (groups k i) g e
    (by rw [residual];exact ladder _ (by omega)) (by rw [residual];exact more _ l) hb
  dsimp only at v ⊢
  rw [residual,bit p,digit p,dense k l,
    show ((!parity k) ^^ e ^^ (!parity k))=e by cases parity k <;> cases e <;> rfl] at v
  cases e <;> simpa [chosen,start,branch,config,RelayRate.value] using v

theorem rejoin (p : 0<k) (a : Nat) (g e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b) :
    let d := groups k a
    let z := run (switched 0 d g e) (delay d k)
    let c := center (2*k) (padding 0 d)
    current z b=some (if e then ⟨.branch,2*k,0⟩ else ⟨.branch,0,3*k⟩) ∧
    z (c+72)=(!e) ∧ z (c+74)=(!e) := by
  have h := bigger k a
  have v := (visit 0 (groups k a) k g e (by rw [residual];exact (normal p a).1)
    (by rw [residual];omega) hb).2.2
  dsimp only at v ⊢
  rw [residual,bit p,(normal p a).2,
      show ((!parity k) ^^ e ^^ parity k)=(!e) by cases parity k <;> cases e <;> rfl,
      ← run_add,show wait (groups k a) (2*k)+4=delay (groups k a) k by unfold wait delay;omega] at v
  cases e <;> simpa [branch,config,RelayRate.value] using v

end Rule30.Two.RelayBypass
