import Rule30.DoubleRelayRulerPath

/-!
The remaining master tape has a normal form independent of its
initial length. Its packet stores the common final selector XOR the
parity of the remaining half-height. Each even height is a valid
program entry, including heights skipped by the original division.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up parity span upper result pass Prefix)
open Choice (board center distance)
open RelayScale (flip flip_resume)
open Feedback.Wall

variable {r z : Row} {n p q d k w : Nat} {g u : Bool}

theorem relabel (v : RelayTrack.Ready mask r n (.send n p) g d)
    (l : n≤2*p) (h : n≤2*q) : RelayTrack.Ready mask r n (.send n q) g d := by
  have a := v.legal
  have b := v.space
  unfold RelayTrack.line at a
  rw [common _ _ l] at a b
  refine ⟨rfl,?_,?_,v.phase⟩
  · rw [RelayTrack.line,common _ _ h];exact a
  rw [common _ _ h];exact b

def Stream (n d : Nat) (u : Bool) (z : Row) :=
  ∃ r, RelayTrack.Ready mask r n (.send n n) (u ^^ parity ((n+1)/2)) d ∧ z=board r n d

theorem packet (n : Nat) (u e : Bool) :
    RelayTrack.pick mask (.send (n+1) (n+1)) (u ^^ parity ((n+1+1)/2) ^^ e)=
      (u ^^ e ^^ parity ((n+1)/2)) := by
  rw [RelayTrack.pick,Ferry.Job.pick,mask,if_pos (by omega),train]
  cases u <;> cases e <;> cases parity ((n+1+1)/2) <;> cases parity ((n+1)/2) <;> rfl

theorem Stream.respond (v : Stream (n+1) d u z) (e : Bool) :
    Stream n d (u ^^ e) (run (RelayBits.change z (n+1) d e) 1036) := by
  obtain ⟨r,a,rfl⟩ := v
  have b := a.feedback e false
  rw [Bool.xor_false,packet,Ferry.Job.next,Nat.add_sub_cancel] at b
  exact ⟨_,relabel b (by omega) (by omega),flip_resume _ _ _ _⟩

theorem Stream.step (v : Stream (n+1) d u z) : Stream n d u (run z 1040) := by
  have h := v.respond false
  rw [Bool.xor_false,RelayBits.change,if_neg (by decide),← run_add] at h
  exact h

theorem Stream.later (v : Stream n d u z) (k : Nat) (h : k≤n) :
    Stream k d u (run z (1040*(n-k))) := by
  induction n generalizing z with
  | zero => rw [show k=0 by omega];exact v
  | succ n ih =>
    by_cases p : k=n+1
    · subst k;rw [Nat.sub_self,Nat.mul_zero,run];exact v
    rw [show n+1-k=n-k+1 by omega,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih v.step (by omega)

theorem Stream.alarm (v : Stream n d u z) (t : Nat) :
    detector.fires (run z t) ↔ t=Choice.time n d ∧ u=false := by
  induction n generalizing z t with
  | zero =>
    obtain ⟨r,a,rfl⟩ := v
    rw [a.terminal,show parity ((0+1)/2)=false by rw [parity,if_pos (by decide)],Bool.xor_false]
    simp [Choice.time,distance]
  | succ n ih =>
    by_cases b : t<1040
    · obtain ⟨r,a,rfl⟩ := v
      exact iff_of_false (a.early (by omega)) (by rw [Choice.later];omega)
    rw [show t=1040+(t-1040) by omega,run_add,ih v.step,Choice.later]
    exact and_congr (by omega) Iff.rfl

def rowAt (x y : Nat) (g : Bool) (n : Nat) :=
  run (install x y g) (1040*(slots x y-n))

theorem start (x y : Nat) (g : Bool) (h : 0<gap x y) :
    Stream (2*gap x y) (padding x y) (result x y g) (rowAt x y g (2*gap x y)) := by
  have p : Prefix (gap x y) (gap x y) := .first h
  obtain ⟨r,v,_,e⟩ := arrive (Stage.entry_valid p) (Stage.entry_later _) g
  have a := v.tape
  rw [pass,Stage.entry_size _ h] at e
  rw [(Stage.entry_later _).raw,Stage.entry_size _ h,Stage.entry_group _ h,
    entry _ h,Bool.xor_false,span] at a
  rw [Stream,show (2*gap x y+1)/2=gap x y by omega]
  exact ⟨r,relabel a (by omega) (by omega),e⟩

theorem stream (x y : Nat) (g : Bool) (h : 0<gap x y) (n : Nat) (l : n≤2*gap x y) :
    Stream n (padding x y) (result x y g) (rowAt x y g n) := by
  have a := (start x y g h).later n l
  rw [rowAt,← run_add,show 1040*(slots x y-2*gap x y)+1040*(2*gap x y-n)=
    1040*(slots x y-n) by rw [upper,span];omega] at a
  exact a

theorem Stream.ready (v : Stream (2*w) d u z) (h : 0<w) :
    ∃ r, Ready r (2*w) w (Stage.entry w) (u ^^ parity w) d ∧ z=board r (2*w) d := by
  obtain ⟨r,a,rfl⟩ := v
  rw [show (2*w+1)/2=w by omega] at a
  refine ⟨r,⟨Stage.entry_valid (.first h),?_⟩,rfl⟩
  rw [(Stage.entry_later w).raw,Stage.entry_size w h,span,entry w h,Bool.xor_false]
  exact relabel a (by omega) (by omega)

end Rule30.Two.RelayRuler
