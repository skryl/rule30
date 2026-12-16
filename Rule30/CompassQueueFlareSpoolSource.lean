import Rule30.CompassQueueFlareSpool

/-! Every initial letter is discarded before the generated pair is consumed. Its final bit distinguishes exact exhaustion from indefinitely productive rewriting. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

variable {n p j : Nat} {b : Bool}

def openAt (n : Nat) (b : Bool) (p : Nat) := p<limit n ∨ b=false
def allowed (n : Nat) (b : Bool) (j : Nat) := j≤2*limit n ∨ b=false

theorem advance (c : Cfg) (j : Nat) :
    iterateSource CTS.next c (j+1)=CTS.next (iterateSource CTS.next c j) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => exact ih (CTS.next c)

theorem succ (n : Nat) (b : Bool) (j : Nat) :
    source n b (j+1)=CTS.next (source n b j) := advance _ _

theorem beginning (n : Nat) (b : Bool) : pair n 0 b=initial n b := by
  rw [pair,if_pos (Nat.zero_le _),pad,List.append_nil,Nat.sub_zero]
  rfl

theorem pair_at (h : openAt n b p) : source n b (2*p)=pair n p b := by
  induction p with
  | zero => exact (beginning n b).symm
  | succ p ih =>
    have l : p<limit n-1 ∨ b=false := h.imp_left (by omega)
    rw [show 2*(p+1)=2*p+1+1 by omega,succ,succ,
      ih (l.imp_left (by omega)),(pair_step ..).2,(single_step _ _ _ l).2]

theorem single_at (h : openAt n b p) :
    source n b (2*p+1)=single n p b := by
  rw [succ,pair_at h,(pair_step ..).2]

theorem tail (n : Nat) (b : Bool) (p : Nat) (h : n<p) :
    pair n p b=low (pad (limit n-1-p) ++ live b) := by rw [pair,if_neg (by omega)]

theorem lone (n : Nat) (b : Bool) :
    single n (limit n-1) b=high [!b] := by
  rw [single,if_neg (by unfold limit;omega),if_neg (by unfold limit;omega),if_neg (by omega)]

theorem posted (n : Nat) (b : Bool) :
    source n b (2*n+2)=low (pad n ++ [false,!b]) ∧
    source n b (2*limit n-2)=low [false,!b] ∧
    source n b (2*limit n-1)=high [!b] := by
  have h : openAt n b (limit n-1) := Or.inl (by unfold limit;omega)
  rw [show 2*n+2=2*(n+1) by omega,pair_at (n:=n) (b:=b) (p:=n+1)
      (Or.inl (by unfold limit;omega)),tail _ _ _ (by omega),show limit n-1-(n+1)=n by
      unfold limit;omega,
    show 2*limit n-2=2*(limit n-1) by unfold limit;omega,
    show 2*limit n-1=2*(limit n-1)+1 by unfold limit;omega,
    pair_at h,tail _ _ _ (by unfold limit;omega),Nat.sub_self,pad,single_at h,lone]
  exact ⟨rfl,rfl,rfl⟩

theorem pending (h : openAt n b p) : ¬CTS.halted (single n p b) := by
  by_cases e : p<limit n-1 ∨ b=false
  · exact (single_step n p b e).1
  have u : p=limit n-1 := by
    have g := h.resolve_right (fun v => e (.inr v))
    have l : ¬p<limit n-1 := fun v => e (.inl v)
    omega
  rw [u,lone]
  exact fun v => by cases v

theorem active (h : j<2*limit n ∨ b=false) : ¬CTS.halted (source n b j) := by
  have l : openAt n b (j/2) := h.imp_left (by omega)
  by_cases e : j%2=0
  · rw [show j=2*(j/2) by omega,pair_at l]
    exact (pair_step ..).1
  rw [show j=2*(j/2)+1 by omega,single_at l]
  exact pending l

theorem done (n : Nat) : source n true (2*limit n)=low [] := by
  rw [show 2*limit n=2*limit n-1+1 by unfold limit;omega,succ,(posted n true).2.2]
  exact (second_zero []).2

theorem halts (n : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (initial n b) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨j,e⟩ => active (n:=n) (j:=j) (.inr rfl) e) (by decide)
  exact iff_of_true ⟨2*limit n,by change CTS.halted (source _ _ _);rw [done];rfl⟩ rfl

theorem difference (n : Nat) (q : Nat) (h : q≤n) (b : Bool) :
    let p := limit n-1-q
    (source n b (2*p+1)).tape=pad q ++ [!b] := by
  dsimp only
  rw [single_at (n:=n) (b:=b) (p:=limit n-1-q) (.inl (by unfold limit;omega)),single,
    if_neg (by unfold limit;omega),if_neg (by unfold limit;omega)]
  cases q with
  | zero => rw [if_neg (by omega)];rfl
  | succ q =>
    rw [if_pos (by unfold limit;omega),show limit n-2-(limit n-1-(q+1))=q by unfold limit;omega]
    change false::(pad q++[false,!b])=false::false::pad q++[!b]
    have z : ∀r,pad r++[false,!b]=false::(pad r++[!b]) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [pad,List.cons_append,List.cons_append,ih];rfl
    rw [z]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool
