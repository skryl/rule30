import Rule30.DoubleRelayBobbinTrackRetrySparseEdit

/-! Intercepts decode a nominal Queue visit, which can lie later
than its two observations. Any finite horizon admits one common
post-write site for all initial tapes of bounded width. On a live
two-cell loop no such fixed shift suffices for all commands. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

def largest := (List.ofFn fun i : Fin p.size => (p.rules i).length).foldr Nat.max 0

def delay (width horizon : Nat) :=
  (Q).P * (2^(3*horizon+3*(width+horizon*largest p))+1)

theorem growth (w : Word) (n : Nat) :
    (tape p w n).length≤w.length+n*largest p := by
  induction n with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | succ n ih =>
    have g : (patch p (3*n) (tape p w n)).length≤largest p := by
      unfold patch Queue.production
      split
      · exact Queue.maxBound (List.mem_ofFn.mpr ⟨_,rfl⟩)
      exact Nat.zero_le _
    rw [tape_next,nextTape,List.length_append,List.length_tail,Nat.succ_mul n]
    omega

theorem postponed {width horizon n : Nat} {w : Word} (a : w.length≤width) (b : n≤horizon) :
    elapsed p w n<delay p width horizon := by
  have bound : Queue.launch (3*n) (tape p w n) ≤ 2^(3*horizon+3*(width+horizon*largest p)) := by
    have e := growth p w n
    have g := Nat.mul_le_mul_right (largest p) b
    have f := Queue.below (3*n) (tape p w n)
    have u := Nat.pow_le_pow_right (by decide : 0<2)
      (by unfold Queue.limit;omega :
        Queue.limit (3*n) (tape p w n)≤3*horizon+3*(width+horizon*largest p))
    exact Nat.le_trans f u
  have v := launch p w n
  unfold delay
  rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul (show 0<(Q).P from (Q).e.positive (Q).i)]
  omega

theorem delayed {width horizon n : Nat} {w : Word} (a : w.length≤width) (b : n≤horizon) :
    let g := delay p width horizon
    elapsed p w n<tick p g (3*n+1) ∧ tick p g (3*n+1)<date p g n ∧
    answer p g (trace g ((Queue.code p).row w)) n=(tape p w n).head? := by
  intro g
  exact ⟨Nat.lt_of_lt_of_le (postponed p a b) (Nat.le_add_right ..),
    (ordered p g n).1,read_raw p g w n⟩

private theorem intact {w : Word} (h : 2≤w.length) : 36≤Queue.body w := by
  cases w with
  | nil => contradiction
  | cons b w =>
    cases w with
    | nil => contradiction
    | cons d w =>
      rw [Queue.body,Queue.body];omega

theorem earlier {n g : Nat} {w : Word} (h : g+Queue.launch 0 w≤n)
    (v : 2≤(tape p w n).length) : date p g n<elapsed p w n := by
  have u : g+Queue.launch 0 w<2^(3*n) := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have q := launch p w n
  rw [Queue.formula (3*n)] at q
  have z := Nat.mul_le_mul_left (2^(3*n))
    (show 37≤Queue.body (tape p w n)+1 by have := intact v;omega)
  have m : 36*2^(3*n)≤elapsed p w n/(Q).P := by omega
  have hp : 0<(Q).P := (Q).e.positive (Q).i
  rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm _ (Q).P,Nat.mul_left_comm] at m
  have a := (bounds p g n).2
  rw [Nat.pow_add _ (3*n),show (2:Nat)^2=4 by rfl,←Nat.mul_assoc (Q).P] at a
  have := Nat.le_mul_of_pos_left (2^(3*n)) hp
  omega

def live : CTS.Program := ⟨1,by decide,fun _ => [true]⟩

theorem no_fixed_delay (g n : Nat) (l : g+55≤n) :
    tape live [true,true] n=[true,true] ∧ date live g n<elapsed live [true,true] n := by
  have h (k : Nat) : tape live [true,true] k=[true,true] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tape_next,ih];rfl
  exact ⟨h n,earlier live l (by rw [h];decide)⟩

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
