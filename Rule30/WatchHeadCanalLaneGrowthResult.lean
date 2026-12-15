import Rule30.WatchHeadCanalLaneGrowthLost

/-! The two-letter experiment. Productive unmarked branches
have unboundedly many commands. The physical detector has one
prepared positive contact and an absorbing negative response. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth

variable (n : Nat)

def intervention (r t : Nat) :=
  let c := sender n true false
  flip (run c.x t) (c.tap r+↑t)

def Interrupted (r t : Nat) :=
  let c := sender n true false
  let y := intervention n r t
  let u := run y (63810-t)
  u (station 0 n+13)=false ∧
  ¬c.Mark 7 3 (fun i => u (i+63810)) ∧
  ¬Watched.alarm.eventually y

theorem interventionAt (r t : Nat) : intervention n r t=edit 0 n r t := by
  dsimp only [intervention]
  rw [senderRow,positive,positiveTap]
  rfl

private theorem combine {r t : Nat} (l : t≤63810) (k : r<9 ∨ r=10)
    (c : run (edit 0 n r t) (63810-t) (station 0 n+13)=false)
    (e : ¬Watched.alarm.eventually (edit 0 n r t)) : Interrupted n r t := by
  dsimp only [Interrupted]
  rw [interventionAt]
  refine ⟨c,?_,e⟩
  have h := damaged n l k
  unfold damage at h
  rw [show T 0=63810 from rfl] at h
  exact h

theorem decisions :
    Interrupted n 1 0 ∧ Interrupted n 4 6930 ∧ Interrupted n 7 6930 ∧
    Interrupted n 7 7362 ∧ Interrupted n 10 63810 := by
  have u := (Lane.early n).2
  refine ⟨combine n (by decide) (by decide) u.1.2.2.1 u.1.2.2.2.2,
    combine n (by decide) (by decide) ?_ ?_,
    combine n (by decide) (by decide) u.2.1.2.2.1 u.2.1.2.2.2.2,
    combine n (by decide) (by decide) u.2.2.2.2.1 u.2.2.2.2.2.2,
    combine n (by decide) (by decide) ?_ ?_⟩
  · rw [vetoSite];exact vetoChild n
  · rw [vetoSite];exact vetoed n
  · have f : High (board 0 n true) (root 0 n) 0 seed := by
      rw [board,if_pos rfl];exact surface 0 n
    have p := (endpoints f 0).2.2.1
    rw [root,Int.sub_add_cancel,show T 0=63810 from rfl] at p
    rw [edit,(pins 0 n).2.2.2,show root 0 n+↑(63810:Nat)=station 0 n+13 by
      unfold root;rw [show T 0=63810 from rfl];omega,show 63810-63810=0 by decide,run,flip,trial,if_pos rfl,p]
    rfl
  have h := (Lane.launch 0 n).2.2.2.2.2.2.1
  rw [Lane.initial,show T 0=63810 from rfl] at h
  rw [edit,(pins 0 n).2.2.2,show root 0 n+↑(63810:Nat)=station 0 n+13 by
      unfold root;rw [show T 0=63810 from rfl];omega]
  exact h

theorem together :
    let c := sender n true false
    let q := sender n true true
    c.tap 1=q.tap 1 ∧ c.tap 4=q.tap 4 ∧
    c.row 385 (c.tap 4)=false ∧ q.row 385 (q.tap 4)=true ∧
    c.row 385 (c.tap 7)=true ∧
    (∀ i≠c.tap 4, c.x i=q.x i) ∧
    Interrupted n 4 6930 ∧ Interrupted n 7 6930 := by
  intro c q
  have a := address n true false
  have b := address n true true
  refine ⟨a.1.trans b.1.symm,a.2.trans b.2.symm,(letters n true false).2.2,
    (letters n true true).2.2,(births n).2.2.1,?_,
    (decisions n).2.1,(decisions n).2.2.1⟩
  intro i h
  unfold c at h
  rw [a.2] at h
  unfold c q
  have j (x : Row) (z : Bool) : trial x (root 0 n+↑(pin true)) z i=x i := by
    rw [trial,if_neg h]
  rw [senderRow,senderRow,layout,layout,j,j]

theorem works (a b : Bool) :
    let x := (code n).row [a,b]
    let c := sender n a b
    x=c.x ∧ c.Loaded program ∧
    (Watched.alarm.eventually x ↔ marked a b) ∧
    (Watched.alarm.eventually x ↔ ∃ i, c.RawReport (Fast.shape program) 3 i 0) ∧
    (a=true ∧ b=false → Watched.Control.First x (8297001+129*n)) ∧
    (¬(a=true ∧ b=false) → ∀ t, ¬Watched.alarm.fires (run x t)) := by
  have e := (result n a b).symm
  refine ⟨(installed n a b).trans (senderRow n a b).symm,loaded n a b,e,e.trans (seen n a b),?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    rw [installed];exact first n
  intro d t h
  rw [installed] at h
  exact dark n a b d ⟨_,h⟩

theorem unbounded (a : Bool) (m : Nat) :
    let k := span m
    let c := sender n a true
    Age.Run program c 0 k (count a true k) ∧
    (current a true k).tape.length>m ∧
    c.parse (c.row (count a true k)) (3*k) (current a true k).tape=true ∧
    (∀ t, ¬Watched.alarm.fires (run c.x t)) := by
  intro k c
  refine ⟨runTo a n k,?_,(launchAt a true n k (grows a k).1).2.1,?_⟩
  · rw [expands];split <;> omega
  intro t h
  unfold c at h
  rw [senderRow] at h
  exact silence n a ⟨_,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
