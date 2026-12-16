import Rule30.TrackLyricBeacon

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackAria (S period)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackDuet (offset mismatch Tail find found base shift site ray read)

theorem acquire {x : Row} {D : Lane} {E T : Nat}
     (a0 : Proper D) (g : Strike.Base x 0) (l : Tail x E)
    (p : 8*blockTime≤T) (z : blockTime∣T) (w : Band D T) :
    let f := camera x D
    6≤site f E T ∧ Rightmost (f (base f T)) (shift f T 0) (site f E T) := by
  let f := camera x D
  let d := offset f T
  have a : mismatch f T d=true := beacon g a0 p z w
  have b : f (base f T) 6≠shift f T 0 6 := by
    unfold mismatch at a
    simpa [shift,TrackDuet.base,d] using a
  refine found (by unfold TrackDuet.base;unfold blockTime at p;omega) b ?_
  intro i v
  change ↑(E+(3*T+d):Nat)<i at v
  change camera x D (3*T+d) i=camera x D (T+d+0) (i-↑(2*T:Nat))
  rw [blank l _ _ _ (by omega),blank l _ _ _ (by omega)]

variable {x : Row} {D : Lane} {E T : Nat}
    (a0 : Proper D) (g : Strike.Base x 0) (l : Tail x E)
    (p : 8*blockTime≤T) (z : blockTime∣T) (w : Band D T)

include p w in
theorem march (x : Row) (n : Nat) (i : Int) (a : ↑n+6≤i) :
    shift (camera x D) T (n+1) i=Rule30.step (shift (camera x D) T n) i := by
  let d := offset (camera x D) T
  have b : d≤3*blockTime := TrackDuet.bound _ _
  have e : camera x D (T+d+n+1) (i-↑(2*T:Nat))=
      Rule30.step (camera x D (T+d+n)) (i-↑(2*T:Nat)) := by
    by_cases r : n≤2*T
    · exact ordinary _ _ _ _ (.inr (w _ (by omega) (by omega)))
    exact ordinary _ _ _ _ (.inl (by omega))
  change camera x D (T+d+(n+1)) (i-↑(2*T:Nat))=_
  rw [←Nat.add_assoc,e]
  unfold Rule30.step shift d
  congr 2 <;> omega

include a0 g l p z w in
theorem follow (n : Nat) :
    let f := camera x D
    Rightmost (f (base f T+n)) (shift f T n) (site f E T+↑n) := by
  obtain ⟨b,c⟩ := acquire a0 g l p z w
  induction n with
  | zero => simpa using c
  | succ n ih =>
    dsimp only at *
    have v := ih.next
    rw [Nat.add_succ,Int.natCast_succ,←Int.add_assoc]
    constructor
    · rw [ordinary _ _ _ _ (.inl (by omega)),march p w _ _ _ (by omega)]
      exact v.1
    intro i a
    rw [ordinary _ _ _ _ (.inl (by omega)),march p w _ _ _ (by omega)]
    exact v.2 i a

include a0 g l p z w in
theorem toggle (n : Nat) :
    ray (camera x D) E T (n+2*T)≠ray (camera x D) E T n := by
  have a := (follow a0 g l p z w (n+2*T)).1
  unfold shift at a
  rw [show T+offset (camera x D) T+(n+2*T)=base (camera x D) T+n by unfold TrackDuet.base;omega,
    show site (camera x D) E T+↑(n+2*T)-↑(2*T:Nat)=site (camera x D) E T+↑n by omega] at a
  exact a

include a0 g l p z w in
theorem parity (m : Nat) :
    (ray (camera x D) E T (2*T*m) == ray (camera x D) E T 0)=decide (m%2=0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ]
    have a := toggle a0 g l p z w (2*T*m)
    have b : decide (m.succ%2=0)= !(decide (m%2=0)) := by
      by_cases u : m%2=0
      · simp [u,show m.succ%2≠0 by omega]
      simp [u,show m.succ%2=0 by omega]
    rw [b,←ih]
    generalize ray (camera x D) E T (2*T*m+2*T)=c at *
    generalize ray (camera x D) E T (2*T*m)=e at *
    cases c <;> cases e <;> cases ray (camera x D) E T 0 <;> simp_all

theorem address (k : Nat) (b : Bool) (v : Word) :
    S*launch (6*k) (b::v)=3*period k+2*period k*(1+b.toNat+4*body v) := by
  rw [Queue.formula,Queue.body,←Nat.mul_assoc,show S*2^(6*k)=period k by rfl,
      Nat.mul_comm 3,Nat.mul_comm 2 (period _),Nat.mul_assoc (period _) 2,←Nat.mul_add]
  congr 1;omega

include a0 g l in
theorem decode (k : Nat) (y : Band D (period k)) (b : Bool) (v : Word) :
    read (camera x D) E (period k) (S*launch (6*k) (b::v))=b := by
  let m := 1+b.toNat+4*body v
  let f := camera x D
  have a := parity a0 g l (TrackAria.wide k) (TrackAria.multiple k) y m
  have e : decide (m%2=0)=b := by
    unfold m
    cases b <;> simp [Bool.toNat] <;> omega
  rw [e] at a
  unfold TrackDuet.read
  rw [address,Nat.add_sub_cancel_left,
      show 3*period k+2*period k*(1+b.toNat+4*body v)+offset f (period k)=
        base f (period k)+2*period k*m by unfold TrackDuet.base m;omega]
  simpa only [TrackDuet.ray,Int.natCast_zero,Int.add_zero,Nat.add_zero] using a

end Rule30.TrackLyric
