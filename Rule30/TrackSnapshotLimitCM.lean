import Rule30.TrackSnapshotLimitTape

/-! Equal observations on a halting input and a looping input of the
fixed universal compiler. The comparison shifts the looping run forward
to match the width of the halting run. From that point the two streams
of right-edge windows and trimmed widths coincide forever. -/
namespace Rule30.TrackSnapshotLimit.CM
open Rotor.Front.Pair.Compass hiding west
open TrackPairRead.Snapshot.Width
open TrackPairRead (height)
open TrackFlag.Glide (P pos)
open DoubleRelay.Bobbin.Track (Fixed.source)
open Tape (input)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1600000

def seed (p : CTS.Program) (w : List Bool) : Seed :=
  ⟨padded p w,west p w,Queue.stop p,left p w,by simpa [run] using right p w 0⟩

theorem realized (p : CTS.Program) (w : List Bool) (t : Nat) :
    newest p w t=bits (seed p w) t := by
  rw [newest,encoded]
  rfl

theorem shift (p : CTS.Program) (z u : List Bool) :
    Queue.stamp p (z++u)=2^(3*z.length)*(P p*Queue.body u)+Queue.stamp p z := by
  simp only [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,Queue.append,P]
  rw [Nat.add_right_comm (Queue.body z),Nat.mul_add,
    Nat.mul_left_comm _ (2^(3*z.length))]
  omega

theorem returns (p : CTS.Program) (n : Nat) :
    DoubleTape.Returns (Queue.panel p).e.seed (Queue.stop p-n) (2^n) := by
  have h : ∀ j>Queue.stop p, (Queue.panel p).e.seed j=false := HeadSplit.above _ _
  have g : DoubleTape.Returns (Queue.panel p).e.seed (Queue.stop p) 1 := by
    intro j l
    obtain ⟨a,b⟩ := Pulse.dark h 1
    by_cases e : j=Queue.stop p
    · rwa [e]
    rw [b _ (by omega),h _ (by omega)]
  simpa only [Nat.one_mul] using g.deep n

/-- The first 3|z|+1 cells agree exactly with the shorter preparation.
Protection covers every elapsed time and every continuation u. -/
theorem common (p : CTS.Program) (z u : List Bool) (t i : Nat) (l : i≤3*z.length) :
    cell (newest p (z++u) t) i=
      frame (Queue.panel p).e.seed (Queue.stamp p z+t) (Queue.stop p-i) := by
  have w : 3*z.length<height (z++u).length :=
    Nat.lt_of_le_of_lt (by rw [List.length_append];omega) Nat.lt_two_pow_self
  have g : height (z++u).length≤lead p (z++u) :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<16))
      (Nat.le_mul_of_pos_left _ (pos p))
  have j : west p (z++u)<Queue.stop p-i := by unfold west Queue.stop;omega
  rw [realized,literal,view]
  change frame (padded p (z++u)) t (Queue.stop p-i)=_
  rw [protectedSuffix p (z++u) t _ j,Queue.encoded,Queue.prepared,←Ruler.add,shift,
    Nat.add_assoc]
  exact (returns p (3*z.length)).repeatAt _ _ _ (by omega)

theorem leadBlock (p : CTS.Program) (z u : List Bool) :
    lead p (z++u)=2^(3*z.length)*(16*P p*height u.length) := by
  rw [lead,blocks,List.length_append,height,height,Nat.mul_add,Nat.pow_add]
  ac_rfl

def Agree (n : Nat) (a b : List Bool) : Prop :=
  a.length=b.length ∧ ∀ i, i≤n → cell a i=cell b i

/-- All equal-width future windows agree, for every pair of tails.
The extra delay is one constant determined by the two initial widths. -/
theorem aligned (p : CTS.Program) (z u v : List Bool) (l : u.length<v.length) :
    ∃ d, 0<d ∧ ∀ t, Agree (3*z.length)
      (newest p (z++v) t) (newest p (z++u) (d+t)) := by
  let a := 16*P p*height u.length
  let b := 16*P p*height v.length
  have e : a<b := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_of_lt (by decide) (by omega)) (Nat.mul_pos (by decide) (pos p))
  let d := 2^(3*z.length)*(b-a)
  have g : lead p (z++u)+d=lead p (z++v) := by
    rw [leadBlock,leadBlock]
    change 2^(3*z.length)*a+2^(3*z.length)*(b-a)=2^(3*z.length)*b
    rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt e)]
  refine ⟨d,Nat.mul_pos (Nat.two_pow_pos _) (by omega),?_⟩
  intro t
  constructor
  · simp only [newest,crop,List.length_ofFn,west]
    omega
  intro i h
  rw [common _ _ _ _ _ h,common _ _ _ _ _ h,Nat.add_left_comm (Queue.stamp p z)]
  exact ((returns p (3*z.length)).repeatAt (b-a) (Queue.stamp p z+t) _ (by omega)).symm

def row (x y t : Nat) := newest Fixed.source (input x y) t

/-- Example 3 on (1,y) halts. On (0,y) it loops. The two windows
are equal for a depth at least exponential in y and at least 3/55
of the full halting cyclic-tag input length. -/
theorem collision (y : Nat) :
    ∃ n d, 3*2^y≤n ∧ 3*(input 1 y).length≤55*n ∧ 0<d ∧
      ∀ t, Agree n (row 1 y t) (row 0 y (d+t)) := by
  obtain ⟨z,u,v,a,b,c,e,g⟩ := Tape.compiled y
  obtain ⟨d,h,j⟩ := aligned Fixed.source z u v e
  refine ⟨3*z.length,d,by omega,by omega,h,?_⟩
  intro t
  rw [row,row,a,b]
  exact j t

theorem transfer {B : Nat} {D : List Bool → Bool} (h : Bounded B D)
    (y : Nat) (l : B≤3*2^y+1) :
    ∃ d, 0<d ∧ ∀ t, D (row 1 y t)=D (row 0 y (d+t)) := by
  obtain ⟨n,d,b,_,g,f⟩ := collision y
  exact ⟨d,g,fun t => h _ _ (f t).1 (fun i k => (f t).2 i (by omega))⟩

def Stops (x y : Nat) := Two.CM.Terminates Two.CM.example3 ⟨0,x,y⟩

/-- A direct separation on compiled CM2 inputs. No appeal to an
external undecidability theorem is needed for either quantifier. -/
theorem noBounded {B : Nat} {D : List Bool → Bool} (h : Bounded B D) :
    (¬∀ x y, (∃ t, D (row x y t)=true) ↔ Stops x y) ∧
    (¬∀ x y, (∀ k, ∃ t, k<t ∧ D (row x y t)=true) ↔ Stops x y) := by
  have yes : Stops 1 B := (Two.CM.example3_result _ _).mpr (by decide)
  have no : ¬Stops 0 B := fun g => Nat.lt_irrefl _ ((Two.CM.example3_result 0 B).mp g)
  obtain ⟨d,_,f⟩ := transfer h B (by have : B<2^B := Nat.lt_two_pow_self;omega)
  constructor
  · intro e
    obtain ⟨t,g⟩ := (e 1 B).mpr yes
    exact no ((e 0 B).mp ⟨d+t,(f t).symm.trans g⟩)
  intro e
  apply no
  apply (e 0 B).mp
  intro k
  obtain ⟨t,l,g⟩ := (e 1 B).mpr yes k
  exact ⟨d+t,by omega,(f t).symm.trans g⟩

end Rule30.TrackSnapshotLimit.CM
