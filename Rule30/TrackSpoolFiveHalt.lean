import Rule30.TrackSpoolFiveSource

/-! For d at least one, any nonempty string with one through four
cold sites halts. In the last two cases the third carry crosses a
single odd write. Its entire output has even blocks, each a zero
run or a sequence of aligned 01 pairs. The next phase thins them all
to pure zeros. The d hypothesis matters. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2200000

def third (p : Bool) : Count → Bool
  | .zero | .one => true
  | .two | .three => p
  | .four => false

def output (n : Nat) (p : Bool) (u : Count) (b : Bool) : Word :=
  if b then match u with
    | .zero => if p then letters (n*8) else Choice.zeros n
    | .one | .three => Choice.zeros (n/4)
    | .two => if p then Choice.zeros n else letters (n*2)
    | .four => if p then Choice.zeros (n*4) else Choice.zeros n
  else []

variable {u : Count} {n d : Nat} {bs : Word}

theorem high (m : Nat) :
    machine.walk true false (Lanes.ones (m*2))=(false,letters (m*2)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_mul,show Lanes.ones (m*2+2)=[true,true]++Lanes.ones (m*2) from rfl,
      Weave.Machine.append,show machine.walk true false [true,true]=(false,payload) from rfl]
    dsimp only
    rw [ih];rfl

theorem round (l : n%8=0) (p : Bool) (u : Count) (b : Bool) (v : u.valid b) :
    machine.walk true (third p u) (action n p u b)=
      (third p (u.move b),output n p u b) := by
  have e (q : Bool) : machine.walk true q (Choice.zeros (n/2))=(q,Choice.zeros (n/4)) := by
    have w := Second.zeroWalk (n/4) true q
    rw [show n/4*2=n/2 by omega] at w
    exact w
  cases u <;> cases b <;> cases p <;>
    simp [Count.valid,Count.move,Count.next,third,action,output] at v ⊢ <;>
    first | rfl | exact Second.zeroWalk _ _ _ | exact e _ | exact high _ | exact Choice.lower _ |
      (rw [active,show n*4*2=n*8 by omega]) | contradiction

theorem erase (l : n%8=0) (p : Bool) (u : Count) (b : Bool) :
    ∃k,machine.walk false false (output n p u b)=(false,Choice.zeros k) := by
  have g (m : Nat) (h : m%2=0) :
      ∃k,machine.walk false false (Choice.zeros m)=(false,Choice.zeros k) := by
    have w := Second.zeroWalk (m/2) false false
    rw [show m/2*2=m by omega] at w
    exact ⟨_,w⟩
  cases u <;> cases b <;> cases p <;>
    simp [output] <;> first | exact ⟨0,rfl⟩ | exact ⟨_,Lanes.plain _⟩ | exact g _ (by omega)

theorem flat (l : n%8=0) (p : Bool) (u : Count) (bs : Word) :
    ∃k,machine.walk false false (emit (output n p) u bs)=(false,Choice.zeros k) := by
  induction bs generalizing u with
  | nil => exact ⟨0,rfl⟩
  | cons b bs ih =>
    obtain ⟨i,t⟩ := erase l p u b
    obtain ⟨j,v⟩ := ih (u.move b)
    rw [emit,Weave.Machine.append,t]
    dsimp only
    rw [v]
    exact ⟨i+j,congrArg (Prod.mk false) (Lanes.extend _ _ _)⟩

theorem eight (a : 0<d) : Depth.maximum d%8=0 := by
  rw [Depth.maximum,Depth.live,show d+(d+1)=d+(d-1)+2 by omega]
  have e : 3≤d+(d-1)+2 := by omega
  rw [show d+(d-1)+2=(d+(d-1)+2-3)+3 by omega,Nat.pow_add]
  exact Nat.mul_mod_left _ _

theorem drain (a : 0<d) (h : Count.fits .zero bs) (b : 3≤bs.count false) :
    Halts CTS.next CTS.halted (Depth.source d bs) := by
  have u : (Count.zero.finish bs).val=bs.count false := by
    rw [Count.amount h,Count.val,Nat.zero_add]
  have t : (Count.zero.finish bs).second=true ∧
      third (Count.zero.finish bs).p (Count.zero.finish bs)=false := by
    cases e : Count.zero.finish bs <;> rw [e] at u <;>
      first | exact ⟨rfl,rfl⟩ | simp [Count.val] at u;omega
  let n := Depth.maximum d
  let p := (Count.zero.finish bs).p
  change Weave.Stops machine.compile (true,Depth.word d 0 bs)
  rw [Track.shifted machine _ (d+3),Weave.Machine.state,Weave.Machine.state,
    Cross.stateAt d _ (Nat.le_refl _)]
  have e : machine.turn (true,Depth.word d (d+1) bs)=Depth.scan n Count.zero.p bs :=
    Depth.lastWalk _ _ _
  rw [e,next _ h (Second.even d),t.1]
  have w : machine.turn (true,emit (action n p) .zero bs)=
      (false,emit (output n p) .zero bs) := by
    have g := visit h true (third p) (round (eight a) p)
    rw [show third p (Count.zero.finish bs)=false from t.2] at g
    exact g
  obtain ⟨k,v⟩ := flat (eight a) p .zero bs
  change Weave.Stops machine.compile (true,emit (action n p) .zero bs)
  rw [Track.shifted machine _ 2,Weave.Machine.state,Weave.Machine.state,
    Weave.Machine.state,w,Weave.Machine.turn]
  change Weave.Stops machine.compile (machine.walk false false (emit (output n p) .zero bs))
  rw [v]
  exact Choice.drain _ _

theorem halts (a : 0<d) (ne : bs≠[]) (h : bs.count false≤4) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ 0<bs.count false := by
  by_cases q : bs.count false≤2
  · exact Second.halts _ ne (by simpa [Second.Count.fits,Second.Count.val] using q)
  exact iff_of_true (drain a (by simpa [Count.fits,Count.val] using h) (by omega)) (by omega)

theorem signal (a : 0<d) (ne : bs≠[]) (h : bs.count false≤4) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ (Count.label (bs.count false)).clear=false := by
  rw [halts a ne h,Count.fresh,decide_eq_false_iff_not];omega

end Rule30.TrackSpool.Five
