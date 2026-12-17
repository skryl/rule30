import Rule30.TrackPairReadSnapshotWidth
import Rule30.DoubleTapeRepeat
import Rule30.Plan.Packed

/-! A fixed right window on the newest trimmed row.

The width is unrestricted metadata. A reader may apply any fixed
Boolean function to it and the first B bits from the right. Two seeds
with the same initial window and width residue give identical readings
at every width common to their futures. Only a prefix can differ. -/
namespace Rule30.TrackSnapshotLimit
open Rotor.Front.Pair.Compass
open TrackPairRead.Snapshot (rightmost)
open TrackPairRead.Snapshot.Width (crop)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- An arbitrary nonempty finite seed, at any spatial translation. -/
structure Seed where
  row : Row
  left : Int
  right : Int
  low : Center.Edge row left
  high : rightmost row right

/-- Newest row between the two occupied extremes, from right to left. -/
def bits (s : Seed) (t : Nat) : List Bool :=
  crop (run s.row t) (s.left-t) (s.right+t)

theorem extremes (s : Seed) (t : Nat) :
    Center.Edge (run s.row t) (s.left-t) ∧ rightmost (run s.row t) (s.right+t) := by
  obtain ⟨h,g⟩ := Pulse.dark s.high.2 t
  refine ⟨s.low.after t,h.trans s.high.1,?_⟩
  intro j l
  have z := g (j-t) (by omega)
  rwa [frame,Int.sub_add_cancel] at z

theorem occupied (s : Seed) : s.left≤s.right := by
  apply Int.le_of_not_gt
  intro l
  exact Bool.false_ne_true ((s.low.2 s.right (by omega)).symm.trans s.high.1)

theorem positive (s : Seed) (t : Nat) : 0<(bits s t).length := by
  have := occupied s
  simp only [bits,crop,List.length_ofFn]
  omega

theorem growth (s : Seed) (t : Nat) :
    (bits s t).length=(bits s 0).length+2*t := by
  have := occupied s
  simp only [bits,crop,List.length_ofFn]
  omega

/-- Missing cells beyond the trimmed word are dark. -/
def cell (w : List Bool) (i : Nat) : Bool := (w[i]?).getD false

def view (s : Seed) (t : Nat) (i : Int) := frame s.row t (s.right-i)

theorem literal (s : Seed) (t i : Nat) : cell (bits s t) i=view s t i := by
  rw [view,frame,show s.right-i+↑t=s.right+t-↑i by omega,cell]
  by_cases l : i<(bits s t).length
  · rw [List.getElem?_eq_getElem l]
    simp only [bits,crop,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_eq_none (Nat.le_of_not_gt l)]
  simp only [bits,crop,List.length_ofFn] at l
  exact ((s.low.after t).2 _ (by omega)).symm

/-- Extensional form, also allowing a width-dependent choice of probes
inside the fixed window or an adaptive test on those bits. -/
def Bounded (B : Nat) (D : List Bool → Bool) : Prop :=
  ∀ u v, u.length=v.length → (∀ i, i<B → cell u i=cell v i) → D u=D v

def sensor (B : Nat) (d : Nat → (Fin B → Bool) → Bool) (w : List Bool) : Bool :=
  d w.length (fun i => cell w i.val)

theorem boundedSensor (B : Nat) (d : Nat → (Fin B → Bool) → Bool) :
    Bounded B (sensor B d) := by
  intro u v l h
  rw [sensor,sensor,l]
  exact congrArg _ (funext fun i : Fin B => h i.val i.isLt)

/-- The extreme live cell is constant. Each further cell costs at
most one doubling of a common period, including from the very start. -/
def period (B : Nat) : Nat := 2^(B-1)

def key (B : Nat) (w : List Bool) : Fin (2^B) :=
  ⟨Plan.Packed.pack (cell w) B,Plan.Packed.pack_lt ..⟩

def phase (B : Nat) (w : List Bool) : Fin (2*period B) :=
  ⟨w.length%(2*period B),Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))⟩

theorem periodic (s : Seed) (B m t i : Nat) (l : i<B) :
    cell (bits s (period B*m+t)) i=cell (bits s t) i := by
  have r : DoubleTape.Returns s.row s.right 1 := by
    intro j h
    obtain ⟨a,b⟩ := Pulse.dark s.high.2 1
    by_cases e : j=s.right
    · rwa [e]
    rw [b _ (by omega),s.high.2 _ (by omega)]
  have q := r.deep (B-1)
  rw [Nat.one_mul] at q
  rw [literal,literal]
  exact q.repeatAt m t (s.right-i) (by omega)

theorem same {x y : Seed} {B : Nat} (h : key B (bits x 0)=key B (bits y 0))
    (t i : Nat) (l : i<B) : cell (bits x t) i=cell (bits y t) i := by
  have g (u : Nat) : ∀ j : Int, j<B → view x u j=view y u j := by
    induction u with
    | zero =>
      intro j b
      by_cases z : j<0
      · rw [view,view,Ruler.origin,Ruler.origin,x.high.2 _ (by omega),y.high.2 _ (by omega)]
      have a := congrArg (fun q : Fin (2^B) => q.val.testBit j.toNat) h
      have c : j.toNat<B := by omega
      simp only [key,Plan.Packed.pack_bit,decide_eq_true c,Bool.true_and,literal,
        Int.toNat_of_nonneg (show 0≤j by omega)] at a
      exact a
    | succ u ih =>
      intro j b
      have step (s : Seed) : view s (u+1) j=
          (view s u j ^^ (view s u (j-1) || view s u (j-2))) := by
        simp only [view,Pulse.update]
        rw [show s.right-(j-1)=s.right-j+1 by omega,
          show s.right-(j-2)=s.right-j+2 by omega]
      rw [step,step,ih _ b,ih _ (show j-1<B by omega),ih _ (show j-2<B by omega)]
  rw [literal,literal]
  exact g t i (by omega)

/-- No eventual-period assumption on the reader or on its width
schedule. Synchronization at equal widths makes that schedule agree. -/
theorem synchronize {B : Nat} {D : List Bool → Bool} (d : Bounded B D)
    {x y : Seed} (h : key B (bits x 0)=key B (bits y 0))
    (e : phase B (bits x 0)=phase B (bits y 0)) (t : Nat)
    (room : (bits x 0).length≤(bits y t).length) :
    ∃ u, (bits x u).length=(bits y t).length ∧ D (bits x u)=D (bits y t) := by
  let a := (bits x 0).length/(2*period B)
  let b := (bits y 0).length/(2*period B)
  have width (s : Seed) : (phase B (bits s 0)).val+
      2*(period B*((bits s 0).length/(2*period B)))=(bits s 0).length := by
    rw [←Nat.mul_assoc]
    exact Nat.mod_add_div _ _
  have ax : (phase B (bits x 0)).val+2*(period B*a)=(bits x 0).length := width x
  have ay : (phase B (bits y 0)).val+2*(period B*b)=(bits y 0).length := width y
  rw [e] at ax
  rw [growth y t] at room
  let u := period B*b+t-period B*a
  have w : (bits x u).length=(bits y t).length := by
    rw [growth,growth y]
    unfold u
    omega
  have j : period B*a+u=period B*b+t := by unfold u;omega
  refine ⟨u,w,d _ _ w ?_⟩
  intro i l
  rw [←periodic x B a u i l,←periodic y B b t i l,j]
  exact same h _ _ l

end Rule30.TrackSnapshotLimit
