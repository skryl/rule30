import Rule30.BobbinLogicTailPrimeEpochSwitchZero

/-!
A single finite observation rule for the arithmetic register at
each rank and width. The accepted windows are independent of the
two input values. The detector is read-only and the register has
a finite first pass, so this is a bounded zero event.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
open Grid.Revisit.Visit.Three.SyncWest
open Arithmetic (Transform Unitriangular)
open Transit.Post (convert)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {d i m x y : Nat} {R : Nat → Nat} {p : Chain.Signs}

def limit (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat) : Int :=
  22*↑(date R i p (2^m-1))

theorem bounded (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat)
    {u v : Row} (a : ∀z : Int,-60≤z → z≤limit R i p m → u z=v z) :
    alarm R i p m u=alarm R i p m v := by
  have c (j : Nat) (l : j<2^m) :
      signal source (date R i p j) u=signal source (date R i p j) v := by
    have e := schedule R i p j (2^m-1-j)
    rw [show j+(2^m-1-j)=2^m-1 by omega] at e
    apply Bool.eq_iff_iff.mpr
    simp only [signal,List.any_eq_true,List.mem_range,List.all_eq_true,beq_iff_eq]
    have q (k : Nat) (b : k<61+22*date R i p j) :
        u (↑k-60)=v (↑k-60) := a _ (by omega) (by unfold limit;omega)
    constructor
    · rintro ⟨r,t,f⟩
      exact ⟨r,t,fun k b => (q k b).symm.trans (f k b)⟩
    rintro ⟨r,t,f⟩
    exact ⟨r,t,fun k b => (q k b).trans (f k b)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [alarm,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨j,l,e,h⟩
    exact ⟨j,l,e,(c j l).symm.trans h⟩
  rintro ⟨j,l,e,h⟩
  exact ⟨j,l,e,(c j l).trans h⟩

theorem decrement (h : Tower seed d R) (hx : x<2^m) (hy : 0<y)
    (e : Split.instruction (physical seed R i p) m x=.dec) :
    let f := physical seed R i p
    let w := patch R i p (Split.setting f m x y)
    alarm R i p m (camera w (interval i))=true ↔ y=1 := by
  have z₀ := exact_zero h i p (positive_input (physical seed R i p) hx hy) (interval i)
  dsimp only at z₀ ⊢
  rw [z₀]
  constructor
  · rintro ⟨k,l,z⟩
    have q : k=1 := Nat.eq_of_mul_eq_mul_left (positive i)
      (l.symm.trans (Nat.mul_one _).symm)
    rw [q,Split.run,Split.run,Split.step] at z
    dsimp only at z
    rw [e,Split.Op.act] at z
    omega
  rintro rfl
  refine ⟨1,(Nat.mul_one _).symm,?_⟩
  rw [Split.run,Split.run,Split.step]
  dsimp only
  rw [e]
  rfl

theorem behavior (h : Tower seed d R) (i : Nat) (p : Chain.Signs)
    (l : legal (physical seed R i p) m x y) :
    let f := physical seed R i p
    let decode := convert f (Split.content f m)
    Split.Behavior f m x y decode (taps R i p (Split.setting f m x y)) := by
  have g := physical_digits h i p
  dsimp only [Split.Behavior]
  intro t
  rw [sampled,sampled,execute g l,convert.spec g (Split.content_digits _ _),←Nat.add_assoc]
  exact ⟨rfl,Split.isolated g m x y t,Split.visible g _ _,
    (Split.changes g _ _).symm,Split.safe _ _ _⟩

def Watched (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat) :=
  let f := physical seed R i p
  ∃decode encode : Transform,
    Unitriangular decode ∧ Unitriangular encode ∧
    (∀w,encode (decode w)=w) ∧ (∀w,decode (encode w)=w) ∧
    ∀x y,legal f m x y →
      let n := Split.setting f m x y
      Split.Behavior f m x y decode (taps R i p n) ∧
      ∀t,alarm R i p m (camera (patch R i p n) t)=true ↔
        ∃k,t=interval i*k ∧ (Split.run f m (x,y) k).2=0

theorem watched (h : Tower seed d R) (i : Nat) (p : Chain.Signs) (m : Nat) :
    Watched R i p m := by
  let f := physical seed R i p
  have a := physical_digits h i p
  have b := Split.content_digits f m
  exact ⟨convert f (Split.content f m),convert (Split.content f m) f,
    convert.unit a b,convert.unit b a,convert.undo a b,convert.undo b a,
    fun _ _ l => ⟨behavior h i p l,exact_zero h i p l⟩⟩

/-- The same reference hierarchy gives every width. Its initial
    patch location varies with the input. Its detector does not. -/
theorem witnessed :
    ∃d R g,Tower seed d R ∧ Connected seed R g ∧ ∀i m,Watched R i (g i) m := by
  obtain ⟨d,R,g,h,c⟩ := connected
  exact ⟨d,R,g,h,c,fun i m => watched h i (g i) m⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
