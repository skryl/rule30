import Rule30.TrackSpoolSkeleton
import Rule30.TrackSpoolCrossSource

/-! A cold population up to 4^d admits exact tracking through
extinction, in any order among arbitrarily many live inputs.
After floor(log2(2c-1))+1 dependent sweeps the last singleton
has vanished. One more sweep leaves only zeros. -/
namespace Rule30.TrackSpool.Skeleton
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {i j k d : Nat} {last : Bool} {w bs : Word}
private theorem eta (s : Weave.State) : (s.1,s.2)=s := rfl

theorem Track.simulate (h : Track i last w (Shift.queue j).2) (l : k≤i) :
    let s := machine.state ((Shift.queue j).1,w) k
    s.1=(Shift.queue (j/2^k)).1 ∧ ∃v,Track (i-k) v s.2 (Shift.queue (j/2^k)).2 := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.div_one,Nat.sub_zero];exact ⟨rfl,_,h⟩
  | succ k ih =>
    obtain ⟨e,v,g⟩ := ih (by omega)
    rw [show i-k=(i-(k+1))+1 by omega] at g
    have r := g.turn
    rw [Nat.div_div_eq_div_mul,←Nat.pow_succ] at r
    rw [Weave.Machine.state]
    dsimp only at r ⊢
    rw [←e,eta] at r
    exact ⟨r.1,_,r.2⟩

theorem leading (a : 0<j) : j/2^j.log2=1 := by
  have lo : 1≤j/2^j.log2 := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.one_mul]
    exact Nat.log2_self_le (Nat.ne_of_gt a)
  have hi : j/2^j.log2<2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←Nat.pow_succ']
    exact Nat.lt_log2_self
  omega

theorem Track.stop (h : Track i last w (Shift.queue j).2) (a : 0<j) (b : j<2^i) :
    ∃n,machine.state ((Shift.queue j).1,w) (j.log2+2)=(false,Choice.zeros n) := by
  have l := (Nat.log2_lt (Nat.ne_of_gt a)).mpr b
  obtain ⟨e,v,g⟩ := h.simulate (Nat.le_of_lt l)
  rw [leading a] at e g
  rw [show i-j.log2=(i-j.log2-1)+1 by omega] at g
  have r := g.turn
  dsimp only at r
  rw [←e,eta,e] at r
  let s := machine.state ((Shift.queue j).1,w) (j.log2+1)
  have p : s.1=false := r.1
  have f : Track (i-j.log2-1) true s.2 [] := r.2
  change ∃n,machine.turn s=(false,Choice.zeros n)
  rw [Weave.Machine.turn,p]
  exact f.erase

def code (bs : Word) := 2*bs.count false-1
def date (d : Nat) (bs : Word) := d+1+(code bs).log2+2

theorem start (d : Nat) (bs : Word) :
    Track (2*d+1) true (Depth.word d (d+1) bs) (Choice.zeros (bs.count false)) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [Depth.word,List.flatMap_cons,←Depth.word,Depth.piece]
    cases b
    · rw [if_neg Bool.false_ne_true,Depth.coldLast,List.count_cons_self]
      exact ih.cold
    rw [if_pos rfl,Depth.live,show d+(d+1)=2*d+1 by omega]
    have h := Track.run false true 1 (fun _ => rfl) ih
    rw [Nat.mul_one] at h
    simpa using h

theorem after (a : 0<bs.count false) (h : bs.count false≤2^(2*d)) :
    ∃n,machine.state (true,Depth.word d 0 bs) (date d bs)=(false,Choice.zeros n) := by
  have l : 0<code bs := by unfold code;omega
  have b : code bs<2^(2*d+1) := by unfold code;rw [Nat.pow_succ];omega
  have e : Shift.queue (code bs)=(true,Choice.zeros (bs.count false)) :=
    Shift.high _ a
  have t : Track (2*d+1) true (Depth.word d (d+1) bs) (Shift.queue (code bs)).2 := by
    rw [e];exact start d bs
  have f := t.stop l b
  rw [e] at f
  rw [date,Nat.add_assoc,Weave.Machine.advance,Cross.stateAt d _ (Nat.le_refl _)]
  exact f

theorem halts (ne : bs≠[]) (h : bs.count false≤2^(2*d)) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ 0<bs.count false := by
  by_cases a : 0<bs.count false
  · obtain ⟨n,e⟩ := after a h
    change Weave.Stops machine.compile (true,Depth.word d 0 bs) ↔ _
    rw [DoubleRelay.Bobbin.Track.shifted machine _ (date d bs),e]
    exact iff_of_true (Choice.drain n false) a
  rw [Cross.detects d (show Cross.Admissible bs from ⟨ne,by omega⟩)];omega

end Rule30.TrackSpool.Skeleton
