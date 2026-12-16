import Rule30.PentaTollSwiftRepeatTick
import Rule30.PentaTollEyeCausal

/-! A slow translation of the seven sites around an open pickup
cannot hide an edit. This says nothing about observing just a
distant detector, or about using a different moving processor. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

/-- Agreement of sites 215 through 221 with a translated row. -/
def Window (x y : Row) (s : Int) := ∀i : Int,215≤i → i≤221 → x i=y (i+s)

/-- Two snapshots of a local reader on adjacent ticks. -/
def Local (x z : Row) :=
  ∃y : Row,∃a c : Int,a-2≤c ∧ c≤a+2 ∧ Window x y a ∧ Window z (Rule30.step y) c

theorem rigid {x y : Row} {a c : Int} {b : Bool}
    (l : a-2≤c) (u : c≤a+2) (p : Window x y a)
    (q : Window (put (Rule30.step x) 220 b) (Rule30.step y) c)
    (m : Rule30.step x 216≠Rule30.step x 218) :
    a=c ∧ Rule30.step x 220=b := by
  have e (i : Int) (lo : 216≤i) (hi : i≤220) : Rule30.step x i=Rule30.step y (i+a) := by
    rw [Rule30.step,Rule30.step,p _ (by omega) (by omega),p i (by omega) (by omega),
      p _ (by omega) (by omega),show i-1+a=i+a-1 by omega,show i+1+a=i+a+1 by omega]
  have f (i j : Int) (lo : 216≤i) (hi : i≤218) (r : i+c=j+a)
      (s : 216≤j) (t : j≤218) : Rule30.step x i=Rule30.step x j := by
    have z := q i (by omega) (by omega)
    rwa [put,if_neg (by omega),r,←e j s (by omega)] at z
  have h : a=c := by
    rcases (show c=a-2 ∨ c=a-1 ∨ c=a ∨ c=a+1 ∨ c=a+2 by omega) with d|d|d|d|d
    · exact False.elim (m (f 218 216 (by decide) (by decide) (by omega) (by decide) (by decide)).symm)
    · apply False.elim
      apply m
      exact ((f 218 217 (by decide) (by decide) (by omega) (by decide) (by decide)).trans
        (f 217 216 (by decide) (by decide) (by omega) (by decide) (by decide))).symm
    · exact d.symm
    · apply False.elim
      apply m
      exact (f 216 217 (by decide) (by decide) (by omega) (by decide) (by decide)).trans
        (f 217 218 (by decide) (by decide) (by omega) (by decide) (by decide))
    exact False.elim (m (f 216 218 (by decide) (by decide) (by omega) (by decide) (by decide)))
  have z := q 220 (by decide) (by decide)
  rw [put,if_pos rfl,←h,←e 220 (by decide) (by decide)] at z
  exact ⟨h,z.symm⟩

variable {p : Program} {d : Nat} {v : Nat → Bool} {f : Stream}
variable (h : Runs p d v f)
include h

theorem Runs.marker (j : Nat) (a : (p j).admit=true) :
    run (f j) 138730 216≠run (f j) 138730 218 := by
  have z := (sent (c:=p j) (a:=state p d v f j) (y:=supply p (j+1))
    (h.live j).installed a).set.edge
  unfold launch at z
  rw [Eye.align] at z
  have m := z 275 (by decide)
  have n := z 277 (by decide)
  rw [drift,Fir.view,←run_add,show (-59:Int)+(0+↑(275:Nat))=216 by decide] at m
  rw [drift,Fir.view,←run_add,show (-59:Int)+(0+↑(277:Nat))=218 by decide] at n
  have e (q : Bool) : (Eye.center q).testBit 275≠(Eye.center q).testBit 277 := by
    cases q <;> decide +kernel
  exact fun r => e _ (m.trans (r.trans n.symm))

def Seen (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) :=
  ∀j,(p j).admit=true →
    Local (film p d v f (length*j+138729)) (film p d v f (length*j+138730))

theorem Runs.seen : Seen p d v f ↔ Arrives p d v f := by
  constructor
  · intro g j a
    have o := g j a
    rw [atSlot _ _ _ _ _ _ (by unfold length;decide),atSlot _ _ _ _ _ _ (by unfold length;decide),
      slot,if_neg (by omega),slot,if_pos ⟨a,Nat.le_refl _⟩,Nat.sub_self,run,write] at o
    obtain ⟨y,r,s,l,u,m,n⟩ := o
    have z := h.marker j a
    have k : run (f j) 138730=Rule30.step (run (f j) 138729) := by
      rw [show 138730=138729+1 by decide,run]
    rw [k] at z n
    rw [new,k]
    exact (rigid l u m n z).2
  intro g j _
  rw [h.unedited.mpr g]
  have u (x : Row) (n : Nat) : run x (n+1)=Rule30.step (run x n) := by rw [run]
  rw [show length*j+138730=length*j+138729+1 by omega,u (f 0) (length*j+138729)]
  exact ⟨run (f 0) (length*j+138729),0,0,by decide,by decide,
    fun _ _ _ => by simp,fun _ _ _ => by simp⟩

/-- The path is even allowed to depend on the input. No assumption
on its initial coordinate or average velocity is required. -/
theorem Runs.tracks :
    (∃y : Row,∃s : Nat → Int, (∀t,s t-2≤s (t+1) ∧ s (t+1)≤s t+2) ∧
      ∀t,Window (film p d v f t) (run y t) (s t)) ↔ Arrives p d v f := by
  constructor
  · rintro ⟨y,s,b,g⟩
    apply h.seen.mp
    intro j _
    let t := length*j+138729
    have z := g (t+1)
    rw [run] at z
    rw [show length*j+138730=t+1 by unfold t;omega]
    exact ⟨run y t,s t,s (t+1),(b t).1,(b t).2,g t,z⟩
  intro a
  rw [h.unedited.mpr a]
  exact ⟨f 0,fun _ => 0,fun _ => by dsimp;decide,fun _ _ _ _ => by simp⟩

end Rule30.Penta.Toll.Swift.Port
