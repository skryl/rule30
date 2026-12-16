import Rule30.ForwardLoomBobbinDrive

/-! A second fixed end condition keeps the write position at four.
The surviving records have a separate growing run for every Y.
The old X records survive between them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
open Logic (bit)

def raised (u : Word) := u.flatMap bit++[false,false,false,false]
def run1 (m : Nat) : Tape := List.replicate m 1
def lanes (u : Word) (m : Nat) (r : Digit) : Tape :=
  u.flatMap (fun b=>if b then run1 m++[r] else [1])

theorem ready (u : Word) :
    scan 0 (raised u)=⟨4,lanes u 0 2⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [raised,List.flatMap_cons,List.append_assoc,←raised,scan.append]
    cases b
    · rw [show (scan 0 (bit false)).write=0 from rfl,ih];rfl
    rw [show (scan 0 (bit true)).write=0 from rfl,ih];rfl

theorem stable (m : Nat) (xs : Tape) :
    send 4 (run1 m++xs)=pre (run1 m) (send 4 xs) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [run1,List.replicate_succ,←run1,List.cons_append,send.cons,
      show next 4 1=4 from rfl,ih]
    rfl

theorem lane (u : Word) (m k : Nat) (r s : Digit)
    (a : send 4 (run1 m++[r])=⟨4,run1 k++[s]⟩) :
    send 4 (lanes u m r)=⟨4,lanes u k s⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [lanes,List.flatMap_cons,←lanes,send.append]
    cases b
    · rw [show send 4 (if false then run1 m++[r] else [1])=⟨4,[1]⟩ from rfl,ih];rfl
    rw [if_pos rfl,a,ih]
    rfl

theorem stage1 (u : Word) (m : Nat) :
    send 4 (lanes u m 2)=⟨4,lanes u m 0⟩ := by
  apply lane
  rw [stable]
  rfl

theorem stage2 (u : Word) (m : Nat) :
    send 4 (lanes u m 0)=⟨4,lanes u m 4⟩ := by
  apply lane
  rw [stable]
  rfl

theorem stage3 (u : Word) (m : Nat) :
    send 4 (lanes u m 4)=⟨4,lanes u (m+1) 2⟩ := by
  apply lane
  rw [stable,run1,run1,List.replicate_succ',List.append_assoc]
  rfl

theorem stages (u : Word) (m : Nat) :
    turns (scan 0 (raised u)) (3*m)=⟨4,lanes u m 2⟩ := by
  induction m with
  | zero => exact ready _
  | succ m ih =>
    rw [Nat.mul_succ,turns,turns,turns,ih]
    change turn (turn (send 4 (lanes u m 2)))=_
    rw [stage1]
    change turn (send 4 (lanes u m 0))=_
    rw [stage2]
    exact stage3 _ _

theorem growth (u : Word) (m : Nat) :
    read (raised u) (stamp (raised u) (3*m))=⟨4,lanes u m 2⟩ := by
  rw [exact,stages]

theorem size (u : Word) (m : Nat) :
    (read (raised u) (stamp (raised u) (3*m))).ones.length=u.length+m*u.count true := by
  rw [growth]
  change (lanes u m 2).length=_
  induction u with
  | nil => simp [lanes]
  | cons b u ih =>
    rw [lanes,List.flatMap_cons,←lanes,List.length_append,ih]
    cases b <;> simp [run1,List.count_cons,Nat.mul_succ] <;> omega

theorem immortal {u : Word} (a : u≠[]) (t : Nat) :
    line source (raised u) t≠[] := by
  intro h
  obtain ⟨n,e⟩ := (halt _).mp ⟨t,h⟩
  have f (i : Nat) : (turns (scan 0 (raised u)) (n+i)).ones=[] := by
    induction i with
    | zero => exact e
    | succ i ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
  have y := f (2*n)
  rw [show n+2*n=3*n by omega] at y
  have z := size u n
  rw [exact,y,List.length_nil] at z
  have := List.length_pos_iff.mpr a
  omega

end Rule30.ForwardLoom.Bobbin.Fifo
