import Rule30.ForwardLoomBobbinDuetOperate
import Rule30.ForwardLoomBobbinSpoolErase

/-! Read a prefix, append its children, and stop before the next high.
This cyclic rotation permits either register to be the active one.
The cut is internal to an ordinary binary tag run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below rep)

def Reach (s t : State) :=
  ∀w j,read w j=s → ∃k,j≤k ∧ read w k=t

variable {s t u : State}

theorem Reach.refl (s : State) : Reach s s :=
  fun _ j h=>⟨j,Nat.le_refl _,h⟩

theorem Reach.thenDo (g : Reach s t) (h : Reach t u) : Reach s u := by
  intro w j e
  obtain ⟨k,a,b⟩ := g w j e
  obtain ⟨l,c,d⟩ := h w k b
  exact ⟨l,Nat.le_trans a c,d⟩

theorem Reach.full {n : Nat} (g : turns s n=t) : Reach s t := by
  intro w j e
  refine ⟨Spool.onwards w j n,?_,by rw [Spool.follow,e,g]⟩
  clear g
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Spool.onwards];omega

theorem cut {w : Word} {j : Nat} {a : Tape} {r : Digit} {v : Tape}
    (e : read w j=⟨4,a++r::v⟩) :
    ∃k,j≤k ∧ read w k=⟨(send 4 a).write,(r::v)++(send 4 a).ones⟩ := by
  obtain ⟨l,b,h,f,_⟩ := Spool.site (t:=j) (xs:=a) (r:=r) (ys:=v)
    (congrArg State.ones e)
  rw [read,h,scan.append,f,scan.write] at e
  have w' : (scan (phase (j+l.length)) (true::b)).write=4 :=
    congrArg State.write e
  have b' : (scan (phase (j+l.length)) (true::b)).ones=r::v :=
    List.append_cancel_left (congrArg State.ones e)
  refine ⟨j+l.length,by omega,?_⟩
  rw [read,sweep h,f,scan.append,b',w']
  rfl

theorem partialPass (a b : Tape) :
    Reach ⟨4,a++b⟩ ⟨(send 4 a).write,b++(send 4 a).ones⟩ := by
  cases b with
  | nil =>
    rw [List.append_nil,List.nil_append]
    exact Reach.full (n:=1) rfl
  | cons r v => exact fun _ _ e=>cut e

def rotate (c : Control) : Control := ⟨Exact.key 4 ⟨4,c.right⟩,c.left⟩

theorem feeds (m : Nat) : send 4 (units m)=⟨4,units m⟩ :=
  Scale.Short.Maps.once (stable m 1)

theorem swap (c : Control) (x y : Nat) :
    Reach (loadPair (rotate c) x y) (loadPair c y x) := by
  have h := partialPass (Exact.key 4 ⟨4,c.right⟩++units (Scale.size x))
    (c.left++units (Scale.size y))
  rw [send.append,Exact.unlock] at h
  change Reach _
    ⟨(send 4 (units (Scale.size x))).write,
      (c.left++units (Scale.size y))++(c.right++(send 4 (units (Scale.size x))).ones)⟩ at h
  rw [feeds] at h
  simpa only [loadPair,lineUp,slot,rotate,List.append_assoc] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
