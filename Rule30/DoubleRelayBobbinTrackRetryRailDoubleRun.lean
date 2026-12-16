import Rule30.DoubleRelayBobbinTrackRetryRailDouble

/-! The phase choices reuse the very same pair on the original-input
boundary. No speculative third or fourth measurement is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Sparse (State Credit specialize)
set_option Elab.async false

variable {p : CTS.Program} {s : Plan} (w : Word)
local notation "Q" => Queue.panel p
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X

theorem shifted (v : Valid p s) {n : Nat} {f : Credit}
    (h : Live p w n (.before f)) (c : Channel) :
    (F (time p s n (.before f) c) ^^ sign f c)=trial p F (3*n) f.base (s n) c := by
  let i := index (3*n) c
  let u := due (3*n) c
  let d := turns f c
  change (raw p F i (s n c) (f.base+(Q).P*(2^i*d)+(Q).P*u) ^^ sign f c)=
      raw p F i (s n c) (f.base+(Q).P*u)
  rw [exposed p w (v n c),exposed p w (v n c),Nat.add_right_comm f.base,
    Ruler.add,Ruler.add,frame w h,Queue.Panel.deck,(Q).offset,(Q).offset,(Q).stride]
  unfold sign
  simp only [d]
  cases ((Q).stream (Queue.launch (3*n) (w.drop n)+u) ((Q).tap i)) <;>
    cases decide (turns f c%2=1) <;> rfl

theorem tentative (v : Valid p s) {n : Nat} {f : Credit} (h : Live p w n (.before f)) :
    interpret f (measure p s F n (.before f))=(w.drop n).head? := by
  simp only [interpret,measure,shifted w v h]
  exact verdict p w (v n) (frame w h)

theorem reuse (p : CTS.Program) (s : Plan) (C : Column) (n : Nat)
    (f : Credit) (h : 2∣f.extension) (a : interpret f (measure p s C n (.before f))=none) :
    let u := measure p s C n (.before f)
    decode u.1 u.2=sense p C (3*n) (specialize p n f).nominal (s n) := by
  have e : (measure p s C n (.before f)).1=
      trial p C (3*n) (specialize p n f).nominal (s n) .head := by
    simp only [measure,time,shift_head p n f h]
    rfl
  by_cases g : f.extension%4=0
  · have z : (measure p s C n (.before f)).2=
        trial p C (3*n) (specialize p n f).nominal (s n) .late := by
      simp only [measure,time,shift_late p n f g]
      rfl
    simp only [e,z]
    rfl
  have b := odd_late h g a
  simp only [sense,←e,b]
  rfl

theorem active (v : Valid p s) (n : Nat) (z : State)
    (h : decode (measure p s F n z).1 (measure p s F n z).2=
      sense p F (3*n) (elapsed p w n) (s n)) :
    finish p n (measure p s F n z) (Sparse.actual p w n)=
      ((tape p w n).head?,State.after (Sparse.actual p w (n+1))) := by
  simp only [finish,h,actual p w (v n),Sparse.advance]

theorem driven (v : Valid p s) {n : Nat} {z : State} (h : Live p w n z) (e : Even z) :
    let u := step p n (measure p s F n z) z
    u.1=(tape p w n).head? ∧ Live p w (n+1) u.2 ∧ Even u.2 := by
  cases z with
  | after c =>
    change c=_ at h
    subst c
    rw [step,active w v n _ rfl]
    exact ⟨rfl,rfl,trivial⟩
  | before f =>
    have z := tentative w v h
    rw [step]
    cases a : interpret f (measure p s F n (.before f)) with
    | some b =>
      have m := (Sparse.original p w h.1 0).trans (z.symm.trans a)
      obtain ⟨j,k⟩ := Sparse.still_live p w h.1 0 m
      exact ⟨j.symm,⟨k,charged w h b⟩,extension_even p f (3*n) b e⟩
    | none =>
      have q := z.symm.trans a
      rw [List.head?_eq_none_iff,List.drop_eq_nil_iff] at q
      have b : specialize p n f=Sparse.actual p w n := by
        rw [show specialize p n=specialize p w.length by rw [Nat.le_antisymm h.1.1 q]]
        exact h.1.2.1
      have y := reuse p s F n f e a
      rw [b] at y
      dsimp only
      rw [b,active w v n _ y]
      exact ⟨rfl,rfl,trivial⟩

theorem ready (v : Valid p s) (n : Nat) :
    Live p w n (reg p s F n) ∧ Even (reg p s F n) := by
  induction n with
  | zero => exact ⟨⟨Sparse.start p w,Nat.dvd_zero _⟩,Nat.dvd_zero _⟩
  | succ n ih => exact (driven w v ih.1 ih.2).2

theorem online (v : Valid p s) (n : Nat) :
    answer p s F n=(tape p w n).head? :=
  (driven w v (ready w v n).1 (ready w v n).2).1

theorem after_input (v : Valid p s) {n : Nat} (l : w.length<n) :
    reg p s F n=.after (Sparse.actual p w n) := by
  have u := (ready w v n).1
  cases k : reg p s F n with
  | before f =>
    rw [k] at u
    exact False.elim (Nat.not_le_of_gt l u.1.1)
  | after c =>
    rw [k] at u
    exact congrArg State.after u

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
