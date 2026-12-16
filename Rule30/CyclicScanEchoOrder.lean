import Rule30.CyclicScanEchoArray

/-! The scans are strictly sequential. The next full simultaneous
write falls strictly between the two reading intervals, with no
interleaving. The final head is at h+2 for every depth. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

theorem sample.partition (f : Nat → List Nat) (n o : Nat)
    (h : ∀ i, Ordered (fresh n (o+i)+1) (floorAt n (o+i+1)) (f i)) (i k : Nat) :
    Ordered (fresh n (o+i)+1) (floorAt n (o+(i+k))) (sample f i k) := by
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
      unfold floorAt fresh at *
      omega
    intro t ht
    rcases List.mem_append.mp ht with c|c
    · have := a.2 t c
      unfold floorAt at *
      omega
    have := b.2 t c
    unfold floorAt fresh at *
    omega

theorem firstOrder (y : Motion) (h : Int) (d m : Nat) :
    Ordered 28 (floorAt (d+m) m) (dates y h d m) := by
  let n := d+m
  have part (i : Nat) : Ordered (fresh n (0+i)+1) (floorAt n (0+i+1))
      (initialDates y (startAt h d) (tap n i)) := by
    rw [initialDates]
    split <;> split <;> simp [Ordered,tap,fresh,floorAt] <;> omega
  have a := sample.partition _ n 0 part 0 m
  simp only [Nat.zero_add] at a
  refine ⟨a.1,?_⟩
  intro t l
  have z := a.2 t l
  exact ⟨by unfold fresh at z;omega,z.2⟩

theorem laterOrder (e : Bool) (y : Motion) (h : Int) (d m o : Nat) :
    Ordered (fresh (d+m) o+1) (floorAt (d+m) (o+m)) (later e y h d m o) := by
  have part (i : Nat) : Ordered (fresh (d+m) (o+i)+1) (floorAt (d+m) (o+i+1))
      (blockDates e y (station h d o) (arrival (d+m) o i)) := by
    rw [blockDates]
    split
    · split <;> simp [Ordered,arrival,tap,fresh,floorAt] <;> omega
    simp [Ordered]
  have a := sample.partition _ (d+m) o part 0 m
  rw [Nat.add_zero,Nat.zero_add] at a
  exact a

theorem separation (n o : Nat) : floorAt n o+371=fresh n o := by
  unfold floorAt fresh;omega

theorem ends (n : Nat) : floorAt n n+113=Gate.stage n := by
  unfold floorAt Gate.stage;omega

theorem stride (h : Int) (d m o : Nat) :
    station h d (o+m)=station h d o+14076*↑m := by unfold station;omega

theorem final (h : Int) (d : Nat) : station h d d=h+2 := by unfold station startAt;omega

end Rule30.CyclicScan.Echo
