import Rule30.GridRevisitQuartRepeat

/-!
A fixed periodic supply uses both physical cells on every visit.
A flip of site 6 flips returned site 7. A flip of site 7 flips
returned site 6. Without edits the four words cycle at even visits.
-/
namespace Rule30.Grid.Revisit.Quart.Raw.Exchange
open HiddenTile

def job (b : Bool) : Job := ⟨[b],0,fun i => [0,3,1,2,0][i.val]!⟩
def control (n : Nat) := decide (n%2=1)
def stream : Feed := fun n => job (control n)
def flip (x : Row) (i : Int) : Row := fun j => if j=i then !x i else x j
def high (s : State) : State := [2,3,0,1][s.val]!
def low (s : State) : State := [1,0,3,2][s.val]!

theorem valid : Valid stream := fun _ _ => Nat.zero_le _
theorem repeats : Repeats stream 0 2 :=
  ⟨by decide,by intro i _;unfold stream control;rw [show (i+2)%2=i%2 by omega]⟩

theorem cost (b : Bool) : duration (job b)=83397 := by
  have h := (Job.geometry (a:=job b) (s:=0) (Nat.zero_le _)).2.2
  change (job b).duration+153*0=79956+1854*1 at h
  unfold duration
  omega

theorem date (n k : Nat) : visits stream n k=83397*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [visits,ih,stream,cost,Nat.mul_succ]

theorem laws (s : State) (b : Bool) :
    let h := s.val.testBit 1
    let l := s.val.testBit 0
    let u := (job b).step s
    u.val.testBit 1=(l ^^ b) ∧ u.val.testBit 0=((h ^^ (l && b)) ^^ (l ^^ b)) := by
  decide +revert +kernel

variable {x y : Row} {s : State} {k : Nat}

theorem edits (a : At x s y) :
    edit x (high s)=flip x 6 ∧ edit x (low s)=flip x 7 := by
  have p := (by decide : ∀s : State,
    (high s).val.testBit 1=(!s.val.testBit 1) ∧
    (high s).val.testBit 0=s.val.testBit 0 ∧
    (low s).val.testBit 1=s.val.testBit 1 ∧
    (low s).val.testBit 0=(!s.val.testBit 0)) s
  constructor <;> funext i
  · by_cases h : i=6
    · subst i
      simp [edit,flip,p.1,a.read.1]
    by_cases l : i=7
    · subst i
      simp [edit,flip,p.2.1,a.read.2]
    simp [edit,flip,h,l]
  by_cases h : i=6
  · subst i
    simp [edit,flip,p.2.2.1,a.read.1]
  by_cases l : i=7
  · subst i
    simp [edit,flip,p.2.2.2,a.read.2]
  simp [edit,flip,h,l]

theorem exchange (a : At x s (supply stream k)) :
    run (flip x 6) 83397 7=(!run x 83397 7) ∧
    run (flip x 7) 83397 6=(!run x 83397 6) := by
  have step (r : Row) (u : State) (h : At r u (supply stream k)) :
      At (run r 83397) ((job (control k)).step u) (supply stream (k+1)) := by
    have e := (h.ready valid).advance (valid _ _)
    rw [stream,cost] at e
    exact e
  have b := (step x s a).read
  have h := (step _ _ (a.editable (high s))).read
  have l := (step _ _ (a.editable (low s))).read
  rw [(edits a).1] at h
  rw [(edits a).2] at l
  rw [h.2,b.2,l.1,b.1]
  exact (by decide +kernel : ∀s : State, ∀b : Bool,
    ((job b).step (high s)).val.testBit 0=(!((job b).step s).val.testBit 0) ∧
    ((job b).step (low s)).val.testBit 1=(!((job b).step s).val.testBit 1)) s (control k)

theorem every (s : State) (k : Nat) :
    let r := run (row stream s) (83397*k)
    run (flip r 6) 83397 7=(!run r 83397 7) ∧
    run (flip r 7) 83397 6=(!run r 83397 6) := by
  rw [←date 0 k]
  exact exchange (returnedAt valid s k)

theorem round (s : State) (k : Nat) :
    let r := run (row stream s) (83397*(2*k))
    let u := run r 166794
    u 6=(((2*(r 6).toNat+(r 7).toNat+3)%4).testBit 1) ∧
    u 7=(((2*(r 6).toNat+(r 7).toNat+3)%4).testBit 0) := by
  have a := returnedAt valid s (2*k)
  rw [date] at a
  have b := a.after valid 2
  rw [date,show 83397*2=166794 by decide] at b
  have p := a.read
  have q := b.read
  simp only [state,stream,control,show (2*k+1)%2=1 by omega,show (2*k+0)%2=0 by omega,
    decide_true,decide_false] at q
  dsimp only
  rw [q.1,q.2,p.1,p.2]
  exact (by decide +kernel : ∀s : State,
    let t := (job true).step ((job false).step s)
    let v := (2*(s.val.testBit 1).toNat+(s.val.testBit 0).toNat+3)%4
    t.val.testBit 1=v.testBit 1 ∧ t.val.testBit 0=v.testBit 0) (state stream 0 s (2*k))

end Rule30.Grid.Revisit.Quart.Raw.Exchange
