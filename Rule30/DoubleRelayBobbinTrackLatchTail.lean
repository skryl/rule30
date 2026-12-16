import Rule30.DoubleRelayBobbinTrackLatchLayout

/-! The last bit lies on the unused odd lane of the guard. The
only possible overlap would be the before lane of the same guard,
also unused. The selector supplies this trailing zero on every high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

def strip := (bank a c).dropLast

private theorem end_residue {M N : Nat} (p : 1<M) (q : 0<N) (h : M∣N) :
    (N-1)%M=M-1 := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => simp at q
  | succ k =>
    rw [Nat.mul_succ,Nat.add_sub_assoc (by omega),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

private theorem unused (l : Lane) (s : Symbol α) (t : (l,s)∈sites a c) :
    ((enlarge a).size c-1)%l.stride (enlarge a).B ≠ l.addr (enlarge a).B (address a s) := by
  intro h
  have p := (enlarge a).base
  have d : 1<(enlarge a).B/2 :=
    Nat.lt_trans (show 1<port a false from Nat.lt_of_lt_of_le (by decide) (port_positive a _))
      (port_inside a _)
  have u : ((enlarge a).size c-1)%Lane.odd.stride (enlarge a).B =
      Lane.odd.addr (enlarge a).B 1 := by
    have g : 1<Lane.odd.stride (enlarge a).B := by rw [Lane.stride];omega
    rw [end_residue g ((enlarge a).size_pos c) ((sound a c).stride .odd),
      Lane.addr,Nat.mod_eq_of_lt g,Lane.offset,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r,v⟩ := Track.address p (inside a s) d h u
  have z : s=Sum.inr .guard := injective a s _ r
  subst s
  have b := ((enlarge a).mem_slots c _ _).mp ((body_site a c _ _).mp t)
  rcases v with rfl|⟨_,g⟩|⟨rfl,_⟩ <;> contradiction

theorem end_bit : (bank a c).getLast?=some false := by
  let L := layout a c
  let i := L.N-1
  have h : i<L.N := Nat.sub_lt ((enlarge a).size_pos c) (by decide)
  have free : L.requests.find? (fun r => i%r.M == r.z)=none := by
    apply List.find?_eq_none.mpr
    intro r t b
    obtain ⟨⟨l,s⟩,e,rfl⟩ := List.mem_map.mp t
    exact unused a c l s e (beq_iff_eq.mp b)
  rw [List.getLast?_eq_getElem?,bank_length]
  change (fill L.N L.requests)[i]?=_
  rw [fill,List.getElem?_ofFn,dif_pos h]
  change some (Track.cell L.requests i)=_
  rw [Track.cell,free]

theorem strip_last : strip a c ++ [false]=bank a c := by
  obtain ⟨xs,h⟩ := List.getLast?_eq_some_iff.mp (end_bit a c)
  rw [strip,h,List.dropLast_concat]

end Rule30.DoubleRelay.Bobbin.Track.Latch
