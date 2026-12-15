import Rule30.WatchHeadCanalDockEcho

/-! Starting from the common negative strip, only original ones
in phase-one positions modify cells. The full strip then moves as
a unit by the first command's duration difference. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)

def add (s : Deck) (m : Nat) (w : Word) (x : Int) : Bool := (List.range w.length).any
  fun j => decide (offset j≤s.gap) && atPin m j==x && (w[2*j+1]?).getD false

def strip (s : Deck) (m : Nat) (w : Word) (x : Int) :=
  s.base (tick m) x ^^ add s m w x

def board (s : Deck) (m : Nat) (w : Word) (x : Int) :=
  strip s m w (x+↑(tick w.length)-↑(tick m))

variable {s : Deck} {m j : Nat} {w v : Word}

theorem unique {i : Nat} (e : atPin m i=atPin m j) : i=j := by
  unfold atPin at e
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := later h;omega
  · exact h
  have := later h;omega

theorem changes (x : Int) :
    add s m w x=true ↔ ∃ i, offset i≤s.gap ∧ x=atPin m i ∧ w[2*i+1]?=some true := by
  simp only [add,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,⟨h,e⟩,g⟩
    refine ⟨i,h,e.symm,?_⟩
    cases r : w[2*i+1]? with
    | none => rw [r] at g;contradiction
    | some b => rw [r] at g;exact congrArg some g
  rintro ⟨i,h,rfl,e⟩
  have p : 2*i+1<w.length := by
    by_cases q : 2*i+1<w.length
    · exact q
    rw [List.getElem?_eq_none (by omega)] at e
    contradiction
  exact ⟨i,by omega,⟨h,rfl⟩,by rw [e];rfl⟩

theorem unchanged (x : Int)
    (h : ∀ i, offset i≤s.gap → w[2*i+1]?=some true → x≠atPin m i) :
    strip s m w x=s.base (tick m) x := by
  have e : add s m w x≠true := by
    intro a
    obtain ⟨i,q,r,p⟩ := (changes x).mp a
    exact h i q p r
  rw [strip,Bool.eq_false_iff.mpr e,Bool.xor_false]

theorem literal (s : Deck) (m : Nat) (w : Word) (j : Nat) (p : offset j≤s.gap) :
    strip s m w (atPin m j)=
      (s.base (tick m) (atPin m j) ^^ (w[2*j+1]?).getD false) := by
  rw [strip]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [changes]
  constructor
  · rintro ⟨i,_,h,e⟩
    have := unique h
    subst i
    rw [e];rfl
  intro h
  refine ⟨j,p,rfl,?_⟩
  cases r : w[2*j+1]? with
  | none => rw [r] at h;contradiction
  | some b => rw [r] at h;exact congrArg some h

theorem head (e : w=prior j++v) : w[2*j+1]?=v.head? := by
  rw [e,←priorSize,List.getElem?_append_right (by omega),Nat.sub_self]
  cases v <;> rfl

theorem former (e : w=prior j++v) {i : Nat} (l : i<j) : w[2*i+1]?=some false := by
  rw [e,List.getElem?_append_left (by rw [priorSize];omega),prior]
  simp [zeros,List.getElem?_replicate,show 2*i<2*j by omega]

theorem unmodified (m : Nat) (e : w=prior j++v) (x : Int) (l : x>atPin m j) :
    strip s m w x=s.base (tick m) x := by
  apply unchanged
  intro i _ h r
  by_cases u : i<j
  · rw [former e u] at h
    contradiction
  by_cases q : i=j
  · subst i;omega
  have := later (by omega : j<i)
  unfold atPin at r l
  omega

theorem available (p : Slot s (offset j) (address j))
    (h : w.length≤m) (u : 2*j+1<m) (e : w=prior j++v) :
    Tune s (tick w.length) (board s m w) (offset j) (v.head?.getD true) := by
  have a : w.length=2*j+1+v.length := by rw [e,List.length_append,priorSize]
  have q : atPin w.length j+↑(tick w.length)-↑(tick m)=atPin m j := by
    unfold atPin;omega
  have z (x : Int) (l : x>atPin w.length j) :
      board s m w x=s.base (tick m) (x+↑(tick w.length)-↑(tick m)) :=
    unmodified m e _ (by omega)
  have b : board s m w (atPin w.length j)=
      (s.base (tick m) (atPin m j) ^^ v.head?.getD false) := by
    rw [board,q,literal _ _ _ _ p.bound,head e]
  cases v with
  | nil =>
    have f : w.length=2*j+1 := by simpa using a
    have g :
        Rightmost (fun i => s.base (tick m) (i+↑(tick w.length)-↑(tick m)))
          (s.base (tick w.length)) (atPin w.length j) := by rw [f];exact generated p u
    refine ⟨?_,fun x l => (z x l).trans (g.2 _ l)⟩
    change board s m w (atPin w.length j)=(s.base (tick w.length) (atPin w.length j) ^^ true)
    have r := g.1
    dsimp only at r
    rw [q] at r
    rw [b,show (([]:Word).head?.getD false)=false from rfl,
      Bool.xor_false,Bool.xor_true,Bool.eq_not_of_ne r]
  | cons c v =>
    have g := original p (by simp at a;omega : 2*j+1<w.length) h
    refine ⟨?_,fun x l => (z x l).trans (g _ (Int.le_of_lt l))⟩
    change board s m w (atPin w.length j)=(s.base (tick w.length) (atPin w.length j) ^^ c)
    have r := g _ (Int.le_refl _)
    rw [q] at r
    rw [b,r]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
