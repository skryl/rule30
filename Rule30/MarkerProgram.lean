import Rule30.MarkerTrack
import Rule30.MarkerEncoding
import Rule30.ReturnProgram

/-!
A delayed packet can carry the instructions for any number of return
hops, or for any finite list of the recurrent register commands. The
fixed-size switch array also admits the standard fixed-tail encoding.
-/
namespace Rule30.Marker
open Motion Reflect
variable {x : Row} {b : Bool} {v : Tape} {j : Int} {k m w : Nat} {u : List Cmd}

theorem Capture.hops (p : Capture x j b w (FastReturn.rail v m)) (room : 16*m≤w)
    (i : Nat) (hi : i≤m) : run x (10*i) (j-6*(i:Int)+1)=b := by
  obtain ⟨z,l,r,s⟩ := p.extension
  rw [s.later _ _ (by omega)]
  exact FastReturn.sample r l i hi

theorem Capture.execute (p : Capture x j b w (program v u)) (room : duration u≤w) :
    Capture (run x (duration u)) j (answer u b) (w-duration u) v := by
  obtain ⟨z,l,r,s⟩ := p.extension
  have h := (show Live z j b (program v u) from ⟨l,r⟩).execute
  refine ⟨_,h.left,h.data,?_⟩
  rw [show j-↑(w-duration u:Nat)=j-w+↑(duration u) by omega]
  exact s.later _

theorem Contact.returning (p : Contact x k b w (FastReturn.rail v m))
    (sync : spacing (23+w)∣k) (room : 16*m≤w)
    (i : Nat) (hi : i≤m) :
    run x (10*k+20+10*i) ((k:Int)-8-6*(i:Int)+1)=(!b) := by
  rw [run_add]
  exact (p.turn sync).hops room i hi

theorem Contact.execute (p : Contact x k b w (program v u))
    (sync : spacing (23+w)∣k) (room : duration u≤w) :
    run x (10*k+20+duration u) ((k:Int)-7)=answer u (!b) := by
  rw [run_add,show (k:Int)-7=k-8+1 by omega]
  exact ((p.turn sync).execute room).incoming.value

namespace Track
open RightMemory

def extent (n : Nat) := 101*(2304*n+1)

private def patch (a : Nat → Nat) : Encoding where
  left := RightMemory.encode.left
  right := ⟨[false],by decide⟩
  start w := -↑(a w.tail.length)
  data w := List.ofFn fun i : Fin (a w.tail.length+14) =>
    row (w.head?.getD false) (Slots.input w.tail) ((i.val:Int)-a w.tail.length)

def encoding := patch extent

theorem outside (w : List Bool) (i : Int) (hi : i< -↑(extent w.length) ∨ 13<i) :
    row b (Slots.input w) i=seed b i := by
  simp only [row]
  rw [if_neg]
  rintro ⟨lt,_,on⟩
  have p : w.length≤(-5-i).toNat/stride := by unfold extent stride at *;omega
  rw [Slots.off _ _ p] at on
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

end Track
end Rule30.Marker
