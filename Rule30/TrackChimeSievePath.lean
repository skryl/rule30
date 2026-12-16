import Rule30.TrackChimeSieveBeat

/-! The firing now selects the head and supplies all the head waits.
Only the appendant still needs the external adjustable tail delay. -/
namespace Rule30.TrackChime.Sieve
open HiddenTile.Ivy.Fifo (Word line takeOne cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

def append (a : Word) : Option Bool → Word
  | some true => a
  | _ => []

/-- One external tail channel. Each bit gets exactly two or three
complete transfers, with gain on the last. -/
def pad : Word → Nat → Nat → Nat × Nat
  | [],u,m => (u,m)
  | b::a,u,m => pad a (8*u) (m+(if b then 3 else 2)*u)

theorem padded (a : Word) (u m : Nat) : pad a u m=(8^a.length*u,m+Drum.value a*u) := by
  induction a generalizing u m with
  | nil => simp [pad,Drum.value,Rotor.Front.Pair.Compass.Queue.body]
  | cons b w ih =>
    rw [pad,ih,Drum.cons,List.length_cons,Nat.pow_succ,Nat.mul_assoc,
      Nat.add_mul _ (8*Drum.value w),Nat.mul_assoc 8,Nat.mul_left_comm (Drum.value w) 8,
      Nat.add_assoc]

variable (p : CTS.Program) (w : Word)

/-- n is the column offset and u the tail delay. The measured
expiry is at ordinary tick n+r, column rim+n. Count advances
on the same ray to column rim+m. The pad completes the eastward
movement before the cursor waits for the next loss. -/
def Step (k : Fin p.size) (n u : Nat) (b : Option Bool) (n' u' : Nat) :=
  ∃r m,(lamp p w n r).expired=true ∧ output p w n r=b ∧
    Count (stream p w r) n (count b) m ∧ pad (append (p.rules k) b) u m=(u',n')

theorem Step.unique (k : Fin p.size) {n u n₁ u₁ n₂ u₂ : Nat} {b₁ b₂ : Option Bool}
    (a : Step p w k n u b₁ n₁ u₁) (b : Step p w k n u b₂ n₂ u₂) :
    b₁=b₂ ∧ n₁=n₂ ∧ u₁=u₂ := by
  obtain ⟨r,m,x,h,g,f⟩ := a
  obtain ⟨s,j,y,l,c,d⟩ := b
  have first {t : Nat} (e : (lamp p w n t).expired=true) :
      diff (Cone.row p w) (rim p w) n t=true ∧
      ∀a,a<t → diff (Cone.row p w) (rim p w) n a=false := by
    rw [lamp,stop,loss,Bool.and_eq_true,untouched] at e
    exact ⟨e.2,e.1⟩
  have eq : r=s := by
    by_cases t : r<s
    · have := (first y).2 _ t
      rw [(first x).1] at this
      contradiction
    by_cases t : s<r
    · have := (first x).2 _ t
      rw [(first y).1] at this
      contradiction
    omega
  subst s
  subst b₁ b₂
  have eq := g.unique c
  subst j
  rw [f] at d
  simp at d
  exact ⟨rfl,d.2,d.1⟩

def Ready (i n u : Nat) := n=Ray.launchAt p w Drum.once i ∧
    (line p w i≠[] → u=Drum.tail (Cone.half p w i) (line p w i))

theorem initial : Ready p w 0 (Drum.arrival (Cone.half p w 0) w) (Drum.tail (Cone.half p w 0) w) := by
  rw [Ready,Drum.opening,show line p w 0=w from rfl]
  exact ⟨rfl,fun _ => rfl⟩

theorem neverEarlier (i : Nat) : duration p w i<duration p w (i+1) := by
  apply strict
  have a (b : Option Bool) : Ray.depth b≤2 := by
    cases b with
    | none => decide
    | some z => cases z <;> decide
  have := a (line p w i).head?
  unfold index base
  omega

theorem attaches (i : Nat) :
    live (Cone.row p w) (rim p w) (Ray.launchAt p w Drum.once (i+1)) (duration p w i)=true := by
  obtain ⟨a,f,g⟩ := exponent p w Drum.once (i+1)
  exact (present (unit p w) f g).mpr (Nat.le_of_lt (neverEarlier p w i))

end Rule30.TrackChime.Sieve
