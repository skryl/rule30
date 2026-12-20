import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoom

/-!
The west exterior of the infinite program is ultimately periodic.
At each additional pair of rays the first T expected input pairs
determine the entire boundary history. Here T is the cost of one
block. The bound 4^T is deliberately coarse.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Commands (Op)
set_option maxRecDepth 5600
set_option maxHeartbeats 2600000

def digit (p : Op) : Nat := p.1.toNat+2*p.2.toNat
def stamp (p : Stream) : Nat → Nat
  | 0 => 0
  | n+1 => 4*stamp p n+digit (p n)
def tape (p : Stream) (i : Int) :=
  let k := (-i).toNat
  let q := lower (k/2) p 0
  if k%2=0 then q.2 else q.1

variable {s : Code} {p q : Stream} {m n : Nat}

theorem digit_bound (p : Op) : digit p<4 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem digit_inj {a b : Op} (h : digit a=digit b) : a=b := by
  obtain ⟨p,q⟩ := a
  obtain ⟨r,s⟩ := b
  revert p q r s
  decide +kernel

theorem stamp_bound (p : Stream) (n : Nat) : stamp p n<4^n := by
  induction n with
  | zero => simp [stamp]
  | succ n ih =>
    have := digit_bound (p n)
    rw [stamp,Nat.pow_succ]
    omega

theorem stamp_same (h : stamp p n=stamp q n) : Same n p q := by
  induction n with
  | zero => intro i z;omega
  | succ n ih =>
    rw [stamp,stamp] at h
    have a := digit_bound (p n)
    have b := digit_bound (q n)
    intro i z
    by_cases e : i=n
    · subst i;exact digit_inj (by omega)
    exact ih (by omega) i (by omega)

theorem determined (g : m<n) (a : skip n p=lower m p) (b : skip n q=lower m q)
    (h : Same n p q) : p=q := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k<n
    · exact h k e
    have z : Same k p q := ih
    have r := z.lower (m:=k-n+1) (k:=m) (by omega)
    rw [←a,←b] at r
    have f := r (k-n) (by omega)
    rwa [skip,skip,show n+(k-n)=k by omega] at f

theorem continuation (a : skip n p=lower m p) (j : Nat) :
    skip n (lower j p)=lower m (lower j p) := by
  rw [skip_lower,a,←lower_add,←lower_add,Nat.add_comm]

theorem pairPeriod (g : m<n) (a : skip n p=lower m p) :
    ∃i j:Nat,i<j ∧ j≤4^n ∧ lower i p=lower j p := by
  obtain ⟨i,j,l,r,z⟩ := Cascade.duplicate (4^n) (fun k=>stamp (lower k p) n)
    (fun _=>stamp_bound _ _)
  exact ⟨i,j,l,r,determined g (continuation a i) (continuation a j) (stamp_same z)⟩

theorem grows {i j : Nat} (f : lower i p=lower j p) (k : Nat) (a : i≤k) :
    lower k p=lower (k-i+j) p := by
  rw [show k-i+j=j+(k-i) by omega,lower_add,←f,←lower_add,show i+(k-i)=k by omega]

theorem loopPeriod (z : s≠[]) :
    ∃d k:Nat,0<k ∧ d+k≤2*4^ticks s ∧
      ∀i:Int,i≤ -(d:Int) → tape (loop s) (i-↑k)=tape (loop s) i := by
  have f := skip_block s (loop s)
  rw [fixed z] at f
  have l : 3*s.length<ticks s := by
    have := List.length_pos_iff.mpr z
    rw [(cost s).2];omega
  obtain ⟨i,j,a,e,h⟩ := pairPeriod l f
  refine ⟨2*i,2*(j-i),by omega,by omega,?_⟩
  intro r d
  have u := grows h ((-r).toNat/2) (by omega)
  unfold tape
  dsimp only
  rw [show (-(r-↑(2*(j-i):Nat))).toNat/2=(-r).toNat/2-i+j by omega,←u,
    show (-(r-↑(2*(j-i):Nat))).toNat%2=(-r).toNat%2 by omega]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
