import Rule30.DoubleRelayAltClock

/-!
Every active pass removes exactly one physical unit of height.
The packet bit is independent of the shape of the remaining tape
through all arithmetic rounds.
-/
namespace Rule30.Two.RelayAlt
open Loop (base span up gap root upper successor)
namespace Stage

variable {a : Stage} {d : Nat}

theorem active (a : Stage) : a.left=0 ↔ a=pair 0 0 ∨ a=back 0 0 := by
  cases a with
  | pair x y => simp [left,up];constructor <;> intro h <;> first | omega |
      obtain ⟨rfl,rfl⟩ := h;decide
  | collect | move | give => rw [left,successor];simp <;> omega
  | out => rw [left];simp <;> omega
  | back r u =>
    simp [left]
    constructor
    · omega
    rintro ⟨rfl,rfl⟩;decide

theorem Legal.step (p : Legal d a) (h : 0<a.left) : Legal d a.next := by
  have u := (not_congr (active a)).mp (by omega)
  cases a with
  | pair x y =>
    cases x <;> cases y <;> simp [Legal,next,gap] at * <;> omega
  | collect r | out r | back r | give r | move r =>
    cases r <;> simp [Legal,next] at * <;> omega

theorem lower (a : Stage) (h : 0<a.left) : a.left=a.next.left+1 := by
  have p := (not_congr (active a)).mp (by omega)
  cases a with
  | pair x y =>
    cases x with
    | zero =>
      cases y with
      | zero => contradiction
      | succ y => simp [next,left,upper,span,gap];omega
    | succ x =>
      cases y with
      | zero => simp [next,left,upper,span,gap];omega
      | succ y =>
        rw [next,left,left,upper,upper,show gap (x+1) (y+1)=gap x y by unfold gap;omega]
        omega
  | collect r u | out r u | back r u | give r u | move r u =>
    cases r with
    | zero =>
      cases u <;> simp [next,left,successor] at * <;> omega
    | succ r =>
      simp only [next,left,show r+1+u=r+(u+1) by omega] <;> omega

theorem raw_next (p : Legal d a) (h : 0<a.left) :
    (a.raw d).next=a.next.raw d := by
  have e := a.lower h
  by_cases b : ∃ x y, a=pair x y
  · obtain ⟨x,y,rfl⟩ := b
    cases x with
    | zero =>
      cases y with
      | zero => contradiction
      | succ y =>
        have u : d=y+1 := by simp [Legal,gap] at p;omega
        rw [u]
        rw [raw,show up 0 (y+1)=0 by simp [up];rfl,Ferry.Job.next,next,raw,paid]
        simp [left,up,span]
        congr 1 <;> omega
        simp
    | succ x =>
      cases y with
      | zero =>
        have u : d=x+1 := by simp [Legal,gap] at p;omega
        rw [u]
        rw [raw,show up (x+1) 0=x+base (x+1)+1 by unfold up;rw [Nat.sub_zero];omega,
          show up 0 (x+1)=0 by simp [up];rfl,Ferry.Job.next,next,raw,paid]
        · simp [left,span];congr 1 <;> omega
        all_goals first | omega | simp
      | succ y =>
        rw [raw,show up (x+1) (y+1)=up x y+1 by
              unfold up;rw [show x+1-(y+1)=x-y by omega];omega,
          show up (y+1) (x+1)=up y x+1 by
              unfold up;rw [show y+1-(x+1)=y-x by omega];omega,
          Ferry.Job.next,next,raw]
  have u : ∀ x y, a≠pair x y := fun x y e => b ⟨x,y,e⟩
  have l := short p u
  have k : a.raw d=a.paid d ∧ a.next.raw d=a.next.paid d := by
    cases a with
    | pair => exact False.elim (u _ _ rfl)
    | collect r | out r | back r | give r | move r => cases r <;> exact ⟨rfl,rfl⟩
  rw [k.1,k.2,paid,paid,Ferry.Job.next]
  congr 1 <;> omega

def turn : Stage → Bool
  | .give 0 _ => true
  | _ => false

def mask (j : Ferry.Job) := (Stage.decode j).turn

def pick : Stage → Bool → Bool
  | .pair x y,g => Choice.select x y g
  | a,g => g ^^ a.turn

theorem picked (p : Legal d a) (g : Bool) : RelayTrack.pick mask (a.raw d) g=a.pick g := by
  rw [RelayTrack.pick,mask,Stage.recover p]
  cases a with
  | pair x y =>
    have z (x y : Nat) : up x y=0 ↔ x=0 := by
      unfold up
      constructor
      · omega
      rintro rfl;rw [Nat.zero_sub];rfl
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

end Rule30.Two.RelayAlt
