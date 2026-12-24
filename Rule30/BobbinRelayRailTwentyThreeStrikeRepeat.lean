import Rule30.BobbinRelayRailTwentyThreeStrikeTurn

/-! On one orbit, the entire eastern prefix can repeat arbitrarily many times with the same deeper operand and output. The next repetition at that address writes the opposite output. All the phases compared here are on ordinary trajectories. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {a : Data} {i j k m t u : Nat}

def again (k : Nat) (a : Data) (i t u : Nat) :=
  ∀v,∀z≥pin i-9,frame (active k a) (t+v) z=frame (active k a) (u+v) z

theorem rewind (g : span k i*m≤t) (a : Data) :
    again k a i t (t-span k i*m) := by
  intro v z l
  conv => lhs; rw [show t+v=t-span k i*m+v+span k i*m by omega]
  exact echo _ _ _ _ _ _ l

theorem nominalBack (g : span k i*m≤t) (a : Data) (j : Nat) :
    sample (idle a) j t=sample (idle a) j (t-span k i*m) := by
  have e := idleEcho a (t-span k i*m) (Reset.duration k i*m)
  rw [←Nat.mul_assoc,←span,Nat.sub_add_cancel g] at e
  unfold sample
  rw [e]

theorem Turn.different (q : Turn k a j t) (g : span k i*m≤t) (h : 0<m) :
    let r := t-span k i*m
    again k a i t r ∧
    sample (active k a) j t 0=sample (active k a) j r 0 ∧
    sample (active k a) j (t+1) 0= !sample (active k a) j (r+1) 0 := by
  let r := t-span k i*m
  have l : r<t := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.mul_pos (positive _ _) h) g)
    (Nat.mul_pos (positive _ _) h)
  have p (v : Nat) (e : v≤t) : sample (active k a) j v 0=sample (idle a) j v 0 :=
    held (fun z u => q.prior z (Nat.lt_of_lt_of_le u e))
  have w := nominalBack (t:=t+1) (k:=k) (i:=i) (m:=m) (by omega) a j
  rw [show t+1-span k i*m=r+1 by unfold r;omega] at w
  change again k a i t r ∧ _=sample (active k a) j r 0 ∧
    _= !sample (active k a) j (r+1) 0
  exact ⟨rewind g a,by rw [p _ (by omega),p r (by omega),nominalBack g a j],
    by rw [q.written,p (r+1) (by omega),w]⟩

theorem Contact.different (q : Contact (active k a) a j t) (g : span k i*m≤t) (h : 0<m) :
    let r := t-span k i*m
    again k a i t r ∧
    tailEq (sample (active k a) j t) (sample (active k a) j r) ∧
    command (sample (active k a) j t)≠command (sample (active k a) j r) := by
  let r := t-span k i*m
  have l : r<t := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.mul_pos (positive _ _) h) g)
    (Nat.mul_pos (positive _ _) h)
  have p := shield (t:=r) (i:=j) (same k a) (fun z u => q.before z (Nat.lt_trans u l))
  have f := nominalBack g a j
  refine ⟨rewind g a,fun z u => ?_,?_⟩
  · exact ((q.fresh (same k a) z u).trans (congrFun f z)).trans (p z u).symm
  intro w
  exact q.changed (w.trans ((q.before r l).trans (congrArg command f.symm)))

def deep (k i n : Nat) := i+1+span k i*n

theorem delayed (k : Nat) (a : Data) (i n j : Nat) (h : deep k i n≤j) :
    ∃t,span k i*n<t ∧ Turn k a j t ∧
      ∀m,0<m → m≤n → (let r := t-span k i*m
        again k a i t r ∧
        sample (active k a) j t 0=sample (active k a) j r 0 ∧
        sample (active k a) j (t+1) 0= !sample (active k a) j (r+1) 0) := by
  obtain ⟨t,w,_,q⟩ := turn k a j
  have l : span k i*n<t := by unfold deep at h;omega
  exact ⟨t,l,q,fun m g e => q.different
    (Nat.le_trans (Nat.mul_le_mul_left _ e) (Nat.le_of_lt l)) g⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
