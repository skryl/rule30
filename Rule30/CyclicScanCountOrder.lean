import Rule30.CyclicScanCountRead

/-! Raw occupancy gates are separated by ten Echo records. Empty and nonempty slots obey the same schedule. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Echo (Motion sample tap blockDates initialDates)

theorem schedule (f : Nat → List Nat) (n o : Nat)
    (h : ∀ i, Ordered (Echo.fresh n (o+10*i)+1) (stopAt n (o+10*i+1)) (f i)) (i k : Nat) :
    Ordered (Echo.fresh n (o+10*i)+1) (stopAt n (o+10*(i+k))) (sample f i k) := by
  induction k generalizing i with
  | zero => simp [sample,Ordered]
  | succ k ih =>
    have a := h i
    have b := ih (i+1)
    rw [sample]
    refine ⟨List.pairwise_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
    · intro x p y q
      have := a.2 x p
      have := b.2 y q
      unfold stopAt Echo.fresh at *
      omega
    intro t ht
    rcases List.mem_append.mp ht with c|c
    · have := a.2 t c
      unfold stopAt at *
      omega
    have := b.2 t c
    unfold stopAt Echo.fresh at *
    omega

theorem ordered (e : Bool) (y : Motion) (k m i : Nat) :
    let c := readings e y k m i
    Ordered (c.write+1) c.cutoff c.due := by
  let n := slots k m
  cases i
  · have a (r : Nat) : Ordered (Echo.fresh n (0+10*r)+1) (stopAt n (0+10*r+1))
        (initialDates y (head k m) (tap n (10*r))) := by
      rw [initialDates]
      split <;> split <;> simp [Ordered,tap,Echo.fresh,stopAt] <;> omega
    have p := schedule _ n 0 a 0 m
    simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at p
    refine ⟨p.1,?_⟩
    intro t h
    have z := p.2 t h
    exact ⟨by change 28≤t;unfold Echo.fresh at z;omega,z.2⟩
  next i =>
    let o := 10*((i+1)*m)
    have a (r : Nat) : Ordered (Echo.fresh n (o+10*r)+1) (stopAt n (o+10*r+1))
        (blockDates e y (portAt k m o) (Echo.arrival n o (10*r))) := by
      rw [blockDates]
      split
      · split <;> simp [Ordered,tap,Echo.arrival,Echo.fresh,stopAt] <;> omega
      simp [Ordered]
    have p := schedule _ n o a 0 m
    rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at p
    exact p

theorem gap (e : Bool) (y : Motion) (k m i : Nat) (l : 0<m) :
    let c := readings e y k m
    (c i).cutoff+6183=(c (i+1)).write := by
  cases i
  · dsimp only [readings,firstRead,again]
    rw [show (0+1)*m=m from Nat.one_mul _]
    unfold stopAt Echo.fresh;omega
  next i =>
    dsimp only [readings,again]
    rw [Nat.succ_mul (i+1),Nat.mul_add 10]
    unfold stopAt Echo.fresh;omega

theorem finalSite (e : Bool) (y : Motion) (k m : Nat) (l : 0<k) :
    (readings e y k m k).site= -516 := by
  cases k
  · omega
  next k =>
    dsimp only [readings,again,portAt]
    rw [Echo.final];rfl

theorem beforeEmpty (e : Bool) (y : Motion) (k m : Nat) (l : 0<m) :
    shift k m+(readings e y k m k).cutoff=date k m 0 := by
  cases k <;> simp only [readings,firstRead,again,stopAt,slots,
      date,width,blanks,shift] <;> omega

end Rule30.CyclicScan.Count
