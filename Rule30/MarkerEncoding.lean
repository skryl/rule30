import Rule30.MarkerSlots

namespace Rule30.Marker.Slots
open RightMemory
open FastReturn (alarm)

def input (w : List Bool) (n : Nat) := w[n]?.getD false

def extent (n : Nat) := 101*(2^n+1)

private def patch (extent : Nat → Nat) : Encoding where
  left := RightMemory.encode.left
  right := ⟨[false],by decide⟩
  start w := -↑(extent w.length)
  data w := List.ofFn fun i : Fin (extent w.length+14) =>
    track (input w) ((i.val:Int)-extent w.length)

def encoding := patch extent

theorem off (w : List Bool) (n : Nat) (hi : w.length≤n) : input w n=false := by
  simp [input,List.getElem?_eq_none hi]

theorem outside (w : List Bool) (i : Int) (hi : i< -↑(extent w.length) ∨ 13<i) :
    track (input w) i=plain i := by
  apply Classical.byContradiction
  intro h
  obtain ⟨k,on,lo,high,_⟩ := differs.mp h
  by_cases past : w.length≤k
  · rw [off w k past] at on;contradiction
  have := disjoint (show k<w.length by omega)
  have := ordered w.length
  have e : far w.length<extent w.length := by have := Nat.two_pow_pos w.length;unfold far rounds extent;omega
  omega

private theorem left (n : Nat) :
    RightMemory.encode.left.read n=col (n+1) 0 := by
  have e := RightMemory.encoded [] (-1-↑n)
  rw [Encoding.row,show RightMemory.encode.start []=0 by rfl,
    if_pos (by omega : -1-(n:Int)<0),
    show (0-(-1-(n:Int))-1).toNat=n by omega,RightMemory.seed,
    if_pos (by omega : -1-(n:Int)≤0),show (-(-1-(n:Int))).toNat=n+1 by omega] at e
  exact e

private theorem zeros (i : Int) (hi : 13<i) : plain i=false := by
  rw [plain,RightMemory.seed,if_neg (by omega),RightMemory.payload]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show 4525<2^13 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem realize (a : Nat → Nat) (eq : a=extent) (w : List Bool) : (patch a).row w=track (input w) := by
  funext i
  simp only [Encoding.row,patch,List.length_ofFn]
  split
  · rename_i h
    rw [eq] at h
    rw [outside w i (Or.inl h),plain,RightMemory.seed,if_pos (by omega),
      left,mod_col,mod_col (-i).toNat]
    congr 1
    subst a
    unfold extent at *
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  have hi : 13<i := by omega
  rw [outside w i (Or.inr hi),zeros i hi]
  simp [Period.read]

theorem physical (w : List Bool) : encoding.row w=track (input w) :=
  realize _ rfl w

theorem accepts (w : List Bool) : alarm.eventually (encoding.row w) ↔ true ∈ w := by
  rw [physical,detects,List.mem_iff_getElem]
  constructor
  · rintro ⟨n,hit⟩
    by_cases lt : n<w.length
    · exact ⟨n,lt,by simpa [input,List.getElem?_eq_getElem lt] using hit⟩
    rw [off _ _ (by omega)] at hit
    contradiction
  rintro ⟨n,lt,hit⟩
  exact ⟨n,by simp [input,List.getElem?_eq_getElem lt,hit]⟩

theorem independent {s t : Nat → Bool} (i : Int)
    (eq : ∀ k, ↑(near k)≤ -i → -i≤↑(far k) → s k=t k) :
    track s i=track t i := by
  have e : (track s i≠plain i) ↔ (track t i≠plain i) := by
    rw [differs,differs]
    constructor <;> rintro ⟨k,on,lo,hi,a⟩ <;> exact ⟨k,by rw [eq k lo hi] at *;assumption,lo,hi,a⟩
  exact (show ∀ a b c : Bool, (a≠c ↔ b≠c) → a=b by decide) _ _ _ e

end Rule30.Marker.Slots
