import Rule30.MarkerBit

/-!
One raw input site per switch. All the other sites of the controller
stay periodic. The first true bit tells us both when and where to read
the inverted data in the incoming register.
-/
namespace Rule30.Marker.Bit
open RightMemory
open Track (stride extent)
open Slots (First input)

def indexOfSite (i : Int) := (-12161-i).toNat/stride

def row (b : Bool) (s : Nat → Bool) : Row := fun i =>
  if i=site (indexOfSite i) then !s (indexOfSite i) else seed b i

variable {s : Nat → Bool} {n : Nat} {b : Bool}

theorem at_site (b : Bool) (s : Nat → Bool) (n : Nat) :
    row b s (site n)=(!s n) := by
  have e : indexOfSite (site n)=n := by rw [indexOfSite,shift];unfold Track.stride;omega
  simp only [row,e,if_true]

theorem background (b : Bool) (n : Nat) : seed b (site n)=true := by
  have e := (Track.ready b).1 (9*count n+11)
  rw [show 0-↑(9*count n+11:Nat)=site n by unfold site;omega,mod_col,
    show (9*count n+11)%101=41 by unfold count;omega] at e
  exact e

theorem local_change (b : Bool) {s r : Nat → Bool} (n : Nat)
    (only : ∀ k, k≠n → s k=r k) (i : Int) (hi : i≠site n) : row b s i=row b r i := by
  simp only [row]
  split
  · rename_i h
    rw [only _ (fun e => hi (h.trans (congrArg site e)))]
  rfl

theorem altered {i : Int} (d : row b s i≠seed b i) : ∃ n, i=site n ∧ s n=true := by
  unfold row at d
  split at d
  · rename_i e
    refine ⟨_,e,?_⟩
    have a : seed b i=true := by exact (congrArg (seed b) e).trans (background b _)
    rw [a] at d
    exact (show ∀ b : Bool, (!b)≠true → b=true by decide) _ d
  contradiction

theorem single (p : First s n) (b : Bool) : Flip (row b s) (seed b) n := by
  constructor
  · intro i hi
    apply Classical.byContradiction;intro d
    obtain ⟨k,rfl,on⟩ := altered d
    rw [shift,shift] at hi
    rw [p.2 k (by unfold Track.stride at *;omega)] at on
    contradiction
  · rw [at_site,background,p.1]
  intro i lo hi
  apply Classical.byContradiction;intro d
  obtain ⟨k,e,_⟩ := altered d
  rw [shift,shift] at e
  unfold Track.stride at *
  omega

theorem catches (p : First s n) (b : Bool) :
    seen (row b s) (10*count n) ∧
    (∀ t : Nat, t<10*count n → ¬seen (row b s) t) ∧
    (∀ i : Nat, i≤count n → run (row b s) (10*i+2) (↑i+1)=b) ∧
    ReturnMemory.In (run (row b s) (10*count n+26)) (↑(count n)-7) (!b) := by
  have a := single p b
  have r := Track.ready b
  exact ⟨(a.first r).1,(a.first r).2,a.data r,a.inbound r⟩

theorem detects (s : Nat → Bool) (b : Bool) :
    (∃ t, seen (row b s) t) ↔ ∃ n, s n=true := by
  constructor
  · rintro ⟨t,a⟩
    apply Classical.byContradiction;intro no
    have e : row b s=seed b := by
      funext i
      apply Classical.byContradiction;intro d
      obtain ⟨k,_,on⟩ := altered d
      exact no ⟨k,on⟩
    rw [e] at a
    exact silent (Track.ready b) t a
  intro e
  obtain ⟨k,h⟩ := Slots.earliest s e
  exact ⟨10*count k,(catches h b).1⟩

private def patch (a : Nat → Nat) : Encoding where
  left := RightMemory.encode.left
  right := ⟨[false],by decide⟩
  start w := -↑(a w.tail.length)
  data w := List.ofFn fun i : Fin (a w.tail.length+14) =>
    row (w.head?.getD false) (Slots.input w.tail) ((i.val:Int)-a w.tail.length)

def encoding := patch extent

theorem outside (w : List Bool) (i : Int) (hi : i< -↑(extent w.length) ∨ 13<i) :
    row b (Slots.input w) i=seed b i := by
  apply Classical.byContradiction;intro d
  obtain ⟨n,rfl,on⟩ := altered d
  rw [shift] at hi
  rw [Slots.off _ _ (by unfold Track.stride Track.extent at *;omega)] at on
  contradiction

private theorem tail_read (n : Nat) :
    RightMemory.encode.left.read n=col (n+1) 0 := by
  have e := RightMemory.encoded [] (-1-↑n)
  rw [Encoding.row,show RightMemory.encode.start []=0 by rfl,
    if_pos (by omega : -1-(n:Int)<0),
    show (0-(-1-(n:Int))-1).toNat=n by omega,RightMemory.seed,
    if_pos (by omega : -1-(n:Int)≤0),show (-(-1-(n:Int))).toNat=n+1 by omega] at e
  exact e

private theorem zeros (b : Bool) (i : Int) (hi : 13<i) : seed b i=false := by
  rw [seed,if_neg (by omega),payload]
  cases b
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show 4525<2^13 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show 4521<2^13 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem realize (a : Nat → Nat) (eq : a=extent) (w : List Bool) :
    (patch a).row w=row (w.head?.getD false) (Slots.input w.tail) := by
  funext i
  simp only [Encoding.row,patch,List.length_ofFn]
  split
  · rename_i h
    rw [eq] at h
    rw [outside w.tail i (Or.inl h),RightMemory.seed,if_pos (by omega),
      tail_read,mod_col,mod_col (-i).toNat]
    congr 1
    subst a
    unfold extent at *
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  have hi : 13<i := by omega
  rw [outside w.tail i (Or.inr hi),zeros _ i hi]
  simp [Period.read]

theorem physical (b : Bool) (w : List Bool) :
    encoding.row (b::w)=row b (Slots.input w) := realize _ rfl _

theorem accepts (b : Bool) (w : List Bool) :
    (∃ t, seen (encoding.row (b::w)) t) ↔ true ∈ w := by
  rw [physical,detects,List.mem_iff_getElem]
  constructor
  · rintro ⟨n,hit⟩
    by_cases lt : n<w.length
    · exact ⟨n,lt,by simpa [Slots.input,List.getElem?_eq_getElem lt] using hit⟩
    rw [Slots.off _ _ (by omega)] at hit
    contradiction
  rintro ⟨n,lt,hit⟩
  exact ⟨n,by simp [Slots.input,List.getElem?_eq_getElem lt,hit]⟩

end Rule30.Marker.Bit
