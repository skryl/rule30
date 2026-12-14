import Rule30.CompassQueueHalfLimit

/-!
Three one-way sensing heads. A head has a position on the record
stream and one observed bit. The controller sees the bits and can
test coincidence, never the numerical positions. Unbounded indices,
multiplication and division occur only in the proof.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half

structure Spot where
  time : Nat
  lit : Bool

structure Device where
  start : Spot → Prop
  step : Spot → Spot → Prop

/-- Advance one head until it coincides with an unmoving target. -/
inductive Align (d : Device) (a : Spot) : Spot → Prop
  | met : Align d a a
  | walk {c c'} : c.time≠a.time → d.step c c' → Align d a c' → Align d a c

/-- A, B, C are the front head, the slower head and the checkpoint.
If B and C coincide, a dark A is silent. Otherwise a dark A signals,
including in the middle of A's two moves. -/
inductive Race (d : Device) : Spot → Spot → Spot → Prop
  | now {a b c} : b.time≠c.time → a.lit=false → Race d a b c
  | middle {a b c a'} : b.time≠c.time → a.lit=true → d.step a a' →
      a'.lit=false → Race d a b c
  | move {a b c a' a'' b'} : b.time≠c.time → a.lit=true → d.step a a' →
      a'.lit=true → d.step a' a'' → d.step b b' → Race d a'' b' c → Race d a b c
  | reset {a b c} : b.time=c.time → a.lit=true → Align d a c →
      Race d a b a → Race d a b c

/-- Start the three heads together. Advance all to B, then A alone. -/
def report (d : Device) :=
  ∃ z b a, d.start z ∧ z.lit=true ∧ d.step z b ∧ b.lit=true ∧ d.step b a ∧ Race d a b b

/-- Semantic certificate for one specific stream. Position n is the
first dark position. The device definition has no access to n. -/
structure Line (d : Device) (n : Nat) where
  pos : Nat → Spot
  origin : ∀ z, d.start z ↔ z=pos 0
  light : ∀ i, i≤n → ((pos i).lit=true ↔ i<n)
  hop : ∀ i, i<n → ∀ z, d.step (pos i) z ↔ z=pos (i+1)
  later : ∀ i, i<n → (pos i).time<(pos (i+1)).time

namespace Line
variable {d : Device} {n : Nat} (h : Line d n) {i j k : Nat}

theorem order (a : i<j) (b : j≤n) : (h.pos i).time<(h.pos j).time := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := h.later j (by omega)
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with e|e
    · rw [e];exact t
    exact Nat.lt_trans (ih e (by omega)) t

theorem align (a : i≤j) (b : j≤n) : Align d (h.pos j) (h.pos i) := by
  induction e : j-i generalizing i with
  | zero => rw [show i=j by omega];exact .met
  | succ k ih =>
    exact .walk (Nat.ne_of_lt (h.order (by omega) b))
      ((h.hop i (by omega) _).mpr rfl) (ih (by omega) (by omega))

theorem restart (a : j≤i) (b : i≤n) :
    Race d (h.pos i) (h.pos j) (h.pos j) ↔ i<n ∧ Race d (h.pos i) (h.pos j) (h.pos i) := by
  constructor
  · intro r
    cases r with
    | now e _ | middle e _ _ _ | move e _ _ _ _ _ _ => exact False.elim (e rfl)
    | reset _ u _ v => exact ⟨(h.light i b).mp u,v⟩
  rintro ⟨u,v⟩
  exact .reset rfl ((h.light i b).mpr u) (h.align a b) v

private theorem stride (a : i+1<n) (b : j<k) (c : k≤n) :
    Race d (h.pos i) (h.pos j) (h.pos k) ↔
      Race d (h.pos (i+2)) (h.pos (j+1)) (h.pos k) := by
  have u := (h.light i (by omega)).mpr (by omega)
  have v := (h.light (i+1) (by omega)).mpr a
  have e := Nat.ne_of_lt (h.order b c)
  constructor
  · intro r
    cases r with
    | now _ f => exact False.elim (by simp [f] at u)
    | middle _ _ z f =>
      rw [(h.hop i (by omega) _).mp z,v] at f
      contradiction
    | move _ _ z _ g f r =>
      obtain rfl := (h.hop i (by omega) _).mp z
      rwa [(h.hop _ a _).mp g,(h.hop _ (by omega) _).mp f] at r
    | reset f _ _ _ => exact False.elim (e f)
  exact fun r => .move e u ((h.hop i (by omega) _).mpr rfl) v
    ((h.hop _ a _).mpr rfl) ((h.hop _ (by omega) _).mpr rfl) r

theorem chase (a : i≤n) (b : j≤k) (c : k≤n) :
    Race d (h.pos i) (h.pos j) (h.pos k) ↔
      n<i+2*(k-j) ∨ (i+2*(k-j)≤n ∧ Race d (h.pos (i+2*(k-j))) (h.pos k) (h.pos k)) := by
  induction e : k-j generalizing i j with
  | zero => rw [show j=k by omega];simp [a,Nat.not_lt.mpr a]
  | succ m ih =>
    by_cases z : i+1<n
    · have v := ih (i:=i+2) (j:=j+1) (by omega) (by omega) (by omega)
      rw [h.stride z (by omega) c,v,show i+2+2*m=i+2*(m+1) by omega]
    have u := Nat.ne_of_lt (h.order (i:=j) (by omega) c)
    refine ⟨fun _ => .inl (by omega),fun _ => ?_⟩
    have dark : (h.pos n).lit=false := by
      exact Bool.eq_false_iff.mpr (fun v => Nat.lt_irrefl _ ((h.light n (by omega)).mp v))
    rcases Nat.eq_or_lt_of_le a with rfl|g
    · exact .now u dark
    have dark : (h.pos (i+1)).lit=false := by rw [show i+1=n by omega];exact dark
    exact .middle u ((h.light _ a).mpr g) ((h.hop _ g _).mpr rfl) dark

theorem threshold (a : 2*i≤n) (p : power i) :
    Race d (h.pos (2*i)) (h.pos i) (h.pos i) ↔ ¬power n := by
  induction e : n-i using Nat.strongRecOn generalizing i with
  | ind m ih =>
    have w := p
    obtain ⟨j,rfl⟩ := w
    have pos := Nat.two_pow_pos j
    rw [h.restart (by omega) a]
    rcases Nat.eq_or_lt_of_le a with rfl|u
    · simp [doubled,p]
    rw [and_iff_right u,h.chase a (by omega) a,show 2*2^j+2*(2*2^j-2^j)=2*(2*2^j) by omega]
    rcases Nat.lt_or_ge n (2*(2*2^j)) with v|v
    · have no := between (k:=j+1) (n:=n) (by rw [Nat.pow_succ];omega)
        (by rw [Nat.pow_succ,Nat.pow_succ];omega)
      exact ⟨fun _ => no,fun _ => .inl v⟩
    have g := ih _ (by show n-2*2^j<m;omega) v ((doubled _).mpr p) rfl
    rw [g,or_iff_right (Nat.not_lt.mpr v),and_iff_right v]

include h in
theorem correct : report d ↔ 0<n ∧ ¬power n := by
  constructor
  · rintro ⟨z,b,a,u,l,w,r,y,f⟩
    obtain rfl := (h.origin _).mp u
    have g := (h.light _ (Nat.zero_le _)).mp l
    obtain rfl := (h.hop _ g _).mp w
    have j := (h.light _ (by omega)).mp r
    obtain rfl := (h.hop _ j _).mp y
    exact ⟨g,(h.threshold (i:=1) (by omega) ⟨0,rfl⟩).mp f⟩
  rintro ⟨g,b⟩
  have j : 1<n := by
    apply Classical.byContradiction
    intro no
    exact b ⟨0,by rw [Nat.pow_zero];omega⟩
  exact ⟨_,_,_,(h.origin _).mpr rfl,(h.light _ (by omega)).mpr g,(h.hop _ g _).mpr rfl,
    (h.light _ (by omega)).mpr j,(h.hop _ j _).mpr rfl,
    (h.threshold (i:=1) (by omega) ⟨0,rfl⟩).mpr b⟩

end Line
end Rule30.Rotor.Front.Pair.Compass.Queue.Half
