import Rule30.PentaHeddleTape

/-! At command 4n one branch exhausts and the other branch has
entered a full configuration cycle. -/
namespace Rule30.Penta.Heddle
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def halts (b : Bool) (n : Nat) :=
  Halts CTS.next CTS.halted (CTS.initial loom (input b n))

theorem drain (n : Nat) : tape true n (4*n)=[] := by
  rw [result]
  induction n with
  | zero => rfl
  | succ n ih => rw [block,ih];rfl

theorem step (n i : Nat) (e : tape false (n+1) (2*i)=block (reply false) (n+1)) :
    tape false (n+1) (2*i+4)=block (reply false) (n+1) := by
  let v := block (reply false) n
  have a : line loom (input false (n+1)) (2*i)=false::false::true::true::v := e
  have b := pairStep _ _ _ _ _ a
  rw [Veil.issue,Veil.issue,if_neg (by decide : false≠true)] at b
  simp at b
  rw [show 2*i+2=2*(i+1) by omega] at b
  have c := pairStep _ v (i+1) true true b
  rw [Veil.issue,Veil.issue,even,odd] at c
  rw [show 2*i+4=2*(i+1)+2 by omega,tape,c]
  exact move (reply false) n

theorem cycle (n i : Nat) :
    tape false (n+1) (4*(n+1)+4*i)=block (reply false) (n+1) := by
  induction i with
  | zero => exact result false (n+1)
  | succ i ih =>
    have z : 4*(n+1)+4*i=2*(2*(n+1)+2*i) := by omega
    rw [z] at ih
    rw [show 4*(n+1)+4*(i+1)=2*(2*(n+1)+2*i)+4 by omega]
    exact step _ _ ih

theorem always (n : Nat) (l : 0<n) (k : Nat) : tape false n k≠[] := by
  cases n with
  | zero => omega
  | succ n =>
    have h : tape false (n+1) (4*(n+1)+4*k)≠[] := by
      rw [cycle,block];simp [reply]
    exact Veil.earlier_live _ _ _ h k (by omega)

theorem exact (b : Bool) (n : Nat) (l : 0<n) : halts b n ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨k,h⟩ => always n l k h) (by decide)
  · exact iff_of_true ⟨4*n,drain n⟩ rfl

theorem firstEmpty (b : Bool) (n k : Nat) (l : k<4*n) : tape b n k≠[] := by
  intro h
  have v := reads b n k l
  rw [h] at v;contradiction

end Rule30.Penta.Heddle
