import Rule30.DoubleRelayBitsDecode

namespace Rule30.Two.RelayBits
namespace Stage

variable {a : Stage} {d : Nat}

theorem active (a : Stage) : a.left=0 ↔ a=pair 0 0 ∨ a=done := by
  cases a <;> simp [left,slots,up] <;> omega

theorem entry_later (w : Nat) : Later (entry w) := by unfold entry;split <;> simp [Later]

theorem Later.next (p : Later a) : Later a.next := by
  cases a with
  | pair i j => exact False.elim (p i j rfl)
  | collect r | scanE r | scanO r | back r | restore r | beginE r | beginO r =>
    cases r <;> simp [Later,next,entry] <;> split <;> simp
  | second r u => cases r <;> cases u <;> simp [Later,next,entry] <;> split <;> simp
  | done => exact p

theorem Legal.step (p : Legal d a) (h : 0<a.left) : Legal d a.next := by
  have e := (not_congr (active a)).mp (by omega)
  cases a
  case' done => contradiction
  case' pair x y =>
    rcases x with _|(_|x) <;> rcases y with _|(_|y) <;>
      simp [Legal,next,gap,magnitude] at * <;> first | omega |
        rw [show d=1 by omega];exact Prefix.first (by decide)
  case' collect r u =>
    change r+u+2=d at p
    cases r with
    | zero => rw [next];apply entry_valid;rw [show d=u+2 by omega];exact Prefix.first (by omega)
    | succ r => simp [next,Legal];omega
  case' second r u =>
    change Prefix d (2*(r+u)+1) at p
    cases r with
    | zero =>
      cases u with
      | zero => change 0<d;have := p.bounds;omega
      | succ u =>
        rw [next];apply entry_valid
        have b := p.child (by omega)
        rw [show (2*(0+(u+1))+1)/2=u+1 by omega] at b;exact b
    | succ r =>
      rw [next];change Prefix d (2*(r+u+1)+1)
      rw [show r+u+1=r+1+u by omega];exact p
  case' restore k =>
    change Prefix d (2*(k+1)) at p
    cases k with
    | zero => exact p.child (by decide)
    | succ k =>
      rw [next];change Prefix d (2*(k+0+2));exact p
  case' back r u =>
    change Prefix d (2*(r+u+2)) at p
    cases r with
    | zero =>
      rw [next];apply entry_valid
      have b := p.child (by omega)
      rw [show (2*(0+u+2))/2=u+2 by omega] at b;exact b
    | succ r =>
      rw [next];change Prefix d (2*(r+(u+1)+2))
      rw [show r+(u+1)=r+1+u by omega];exact p
  case' scanE r u =>
    change Prefix d (2*(r+u+2)) at p
    cases r <;> simp [next,Legal,magnitude] <;>
      exact (congrArg (Prefix d) (by omega : 2*( _ )=2*( _ ))).mp p
  case' scanO r u =>
    change Prefix d (2*(r+u+1)+1) at p
    rw [next];change Prefix d (2*(r+(u+1))+1)
    rw [show r+(u+1)=r+u+1 by omega];exact p
  case' beginE k => cases k <;> exact p
  case' beginO k => exact p

theorem lower (a : Stage) (h : 0<a.left) : a.left=a.next.left+1 := by
  have e := (not_congr (active a)).mp (by omega)
  cases a with
  | done => contradiction
  | pair x y =>
    rcases x with _|(_|x) <;> rcases y with _|(_|y) <;>
      simp [next,left,slots,up] at * <;> omega
  | second r u => cases r <;> cases u <;> simp [next,entry] <;> first | split <;> simp [left] <;> omega | simp [left] <;> omega
  | collect r | scanE r | scanO r | back r | beginE r | restore r | beginO r =>
    cases r <;> simp [next,entry] <;> first | split <;> simp [left] <;> omega | simp [left] <;> omega

theorem raw_next (p : Legal d a) (h : 0<a.left) :
    (a.raw d).next=a.next.raw d := by
  have e := a.lower h
  by_cases b : ∃ x y, a=pair x y
  · obtain ⟨x,y,rfl⟩ := b
    change gap x y=d at p
    have z (a b : Nat) : up (a+1) (b+1)=up a b+1 := by unfold up;omega
    cases x with
    | zero =>
      cases y with
      | zero => contradiction
      | succ y =>
        rw [raw,show up (y+1) 0=3*y+2+1 by unfold up;omega,show up 0 (y+1)=0 by simp [up]]
        simp only [Ferry.Job.next]
        cases y <;> simp [next,raw,left,slots,span,gap] at * <;> omega
    | succ x =>
      cases y with
      | zero =>
        rw [raw,show up (x+1) 0=3*x+2+1 by unfold up;omega,show up 0 (x+1)=0 by simp [up]]
        simp only [Ferry.Job.next]
        cases x <;> simp [next,raw,left,slots,span,gap] at * <;> omega
      | succ y => rw [raw,z,z,Ferry.Job.next,next,raw]
  have u : Later a := fun x y e => b ⟨x,y,e⟩
  have l := short p u
  rw [u.raw,u.next.raw,Ferry.Job.next]
  congr 1 <;> omega

def turn : Stage → Bool
  | .second 0 (_+1) => true
  | _ => false

def mask (j : Ferry.Job) := (Stage.decode j).turn

def pick : Stage → Bool → Bool
  | .pair x y,g => Choice.select x y g
  | a,g => g ^^ a.turn

theorem picked (p : Legal d a) (g : Bool) : RelayTrack.pick mask (a.raw d) g=a.pick g := by
  rw [RelayTrack.pick,mask,Stage.recover p]
  cases a with
  | pair x y =>
    have z (x y : Nat) : up x y=0 ↔ x=0 := by unfold up;omega
    cases g <;> simp [raw,Ferry.Job.pick,pick,Choice.select,z,turn]
  | _ => rfl

end Stage
structure Ready (r : Row) (n d : Nat) (a : Stage) (g : Bool) (pad : Nat) : Prop where
  valid : Stage.Legal d a
  tape : RelayTrack.Ready Stage.mask r n (a.raw d) g pad

variable {r : Row} {n d pad : Nat} {a : Stage} {g : Bool}

theorem Ready.size (v : Ready r n d a g pad) : n=a.left :=
  v.tape.exactSize.trans (Stage.raw_size d a)

theorem Ready.feedback (v : Ready r (n+1) d a g pad) (e f : Bool) :
    Ready (Choice.returned r e f) n d a.next (a.pick (g ^^ e) ^^ f) pad := by
  have p : 0<a.left := by rw [← v.size];omega
  have h := v.tape.feedback e f
  rw [Stage.picked v.valid,Stage.raw_next v.valid p] at h
  exact ⟨v.valid.step p,h⟩

theorem Ready.next (v : Ready r (n+1) d a g pad) :
    Ready (Recurrent.frame r 80) n d a.next (a.pick g) pad := by
  simpa only [Choice.returned_false,Bool.xor_false] using v.feedback false false

end Rule30.Two.RelayBits
