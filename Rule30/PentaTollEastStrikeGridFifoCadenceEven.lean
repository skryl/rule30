import Rule30.PentaTollEastStrikeGridFifoCadenceBank

/-! The even selector has one high at the junk address, and the
first cell of every other request on it is low. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (Lane Alphabet Sym Z trim)
open Track.Latch (enlarge bank)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

theorem frameLow (u v : Word) (z w j n d : Nat) (l : d<z) :
    (trim 0 j n ((Track.frame u z w).drop d) v)[0]?=some false := by
  have p : 0<((Track.frame u z w).drop d).length := by
    rw [List.length_drop,Track.frame,List.length_append,List.length_append,Track.Z_length];omega
  rw [trim,List.drop_zero,List.append_assoc,List.getElem?_append_left p,
    List.getElem?_drop,Nat.add_zero,Track.frame,List.append_assoc,
    List.getElem?_append_left (by rw [Track.Z_length];omega),Z,List.getElem?_replicate,
    if_pos l]

variable {α : Type} (a : Alphabet α) (c : Track.Controller α) {i : Nat}

theorem evenPayload (s : Sym α) (g : s≠.junk) :
    (a.payload c .even s)[0]?=some false := by
  have f : a.front .even s=0 := by
    rw [Alphabet.front,Lane.offset,Lane.stride,Nat.div_eq_of_lt]
    have := a.inside s
    omega
  rw [a.trimmed c g rfl,f,Alphabet.left,Alphabet.block]
  exact frameLow _ _ _ _ _ _ 0 (a.positive (Track.parts_left c .even s))

theorem evenHeader (b : Bool) :
    (Track.Latch.headData a c .even b)[0]?=some false := by
  rw [Track.Latch.headData,if_pos (show Track.live .even=true from rfl),Track.Latch.lead,Track.Latch.headBlock]
  apply frameLow
  have := Track.Latch.port_positive a b
  cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem evenRequest (s : Track.Latch.Symbol α) (g : Track.Latch.address a s≠0) :
    ((Track.Latch.layout a c).data .even s)[0]?=some false := by
  cases s with
  | inl b => exact evenHeader a c b
  | inr s =>
    have k : s≠.junk := by intro e;subst s;exact g rfl
    exact evenPayload _ _ s k

theorem evenHigh :
    (bank a c)[4*(enlarge a).B]?=some true := by
  have y := congrArg (·[0]?) (Track.Latch.Edge.support a c .even rfl)
  simp only [Track.Latch.view,Track.pick_at_of_pos (Lane.even.positive (enlarge a).base),Nat.mul_zero,
    Nat.zero_add,List.getElem?_replicate] at y
  rw [if_pos _] at y
  · exact y
  have := (enlarge a).min_room c .even
  have := (enlarge a).capacity_pos c
  omega

theorem zones {z : Nat} (l : Lane) (s : z<2097152/2)
    (g : i%l.stride 2097152=l.addr 2097152 z)
    (p : 0<i) (h : i<11534336) :
    Track.live l=false ∨ l=.even ∧ i+z=8388608 := by
  obtain ⟨k,e⟩ := l.position (by decide) s g
  cases l <;> simp only [Lane.offset,Lane.stride] at e <;>
    first | exact .inl rfl | exact .inr ⟨rfl,by omega⟩ | omega

theorem other (size : (enlarge a).B=2097152) (p : 0<i) (h : i<11534336)
    (ne : i≠8388608) :
    Track.cell (Track.Latch.layout a c).requests i=false := by
  rw [Track.cell]
  split
  · rfl
  rename_i r e
  have z := List.find?_some e
  rw [beq_iff_eq] at z
  have m := List.mem_of_find?_eq_some e
  obtain ⟨⟨l,s⟩,_,rfl⟩ := List.mem_map.mp m
  change i%l.stride (enlarge a).B=l.addr (enlarge a).B (Track.Latch.address a s) at z
  have v := Track.Latch.inside a s
  rw [size] at v z
  rcases zones l v z p h with g|⟨rfl,u⟩
  · exact blank a c l s g _
  change ((Track.Latch.layout a c).data .even s)[i/Lane.even.stride (enlarge a).B]?.getD false=_
  rw [size,Lane.stride,Nat.div_eq_of_lt (by omega),evenRequest a c s (by omega)]
  rfl

theorem longEnough (size : (enlarge a).B=2097152) : 11534336≤(bank a c).length := by
  have e := (enlarge a).capacity_pos c
  rw [Track.Latch.bank_length,Track.Alphabet.size,size]
  omega

theorem pair (size : (enlarge a).B=2097152) (h : i<11534336) :
    (bank a c)[i]?=some (decide (i=0 ∨ i=8388608)) := by
  by_cases z : i=0
  · rw [z,Track.Latch.Edge.bank_start];rfl
  by_cases t : i=8388608
  · have e := evenHigh a c
    rw [size] at e
    rw [t]
    exact e
  have l : i<(Track.Latch.layout a c).N := by
    rw [show (Track.Latch.layout a c).N=(enlarge a).size c from rfl,←Track.Latch.bank_length]
    exact Nat.lt_of_lt_of_le h (longEnough a c size)
  change (Track.fill (Track.Latch.layout a c).N (Track.Latch.layout a c).requests)[i]?=_
  rw [Track.fill,List.getElem?_ofFn,dif_pos l]
  change some (Track.cell (Track.Latch.layout a c).requests i)=_
  rw [other a c size (by omega) h t,decide_eq_false (by omega)]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
