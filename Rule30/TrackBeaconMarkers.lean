import Rule30.TrackBeaconFrames

/-! The common program begins high. Entries 3 and 6 lie outside
all lane requests. Consequently two initial command bits in a frame
distinguish both active slot types and a neutral. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin Track
set_option Elab.async false

theorem high {α : Type} (a : Alphabet α) (c : Controller α) :
    (a.program c)[0]?=some true := by
  have e := a.filled c (l:=.odd) (s:=.junk) rfl rfl
  rw [Alphabet.block_junk,Lane.stride,Lane.offset,expand,Alphabet.tape_junk,Alphabet.extra] at e
  have n : 0<a.room c .odd := by
    rw [Alphabet.room,Lane.stride,Alphabet.size,show 0< _ ↔ 1≤ _ from Iff.rfl,Nat.le_div_iff_mul_le (by have := a.base;omega)]
    have l := Nat.le_mul_of_pos_right (16*a.B) (a.capacity_pos c)
    have := a.base
    omega
  have g := congrArg (fun u : Word => u[0]?) e
  dsimp only at g
  rw [pick_at_of_pos (by have := a.base;omega : 0<8*a.B),Nat.mul_zero,Nat.zero_add,
    List.getElem?_replicate,if_pos n] at g
  exact g

theorem unused (l : Lane) (v : Sym (Script.Deck.Cell Script.PC)) (i : Nat) (a : 0<i) (g : i≤6) :
    i%l.stride Script.alphabet.B≠l.addr Script.alphabet.B (Script.alphabet.place v) := by
  intro h
  obtain ⟨k,e⟩ := l.position Script.alphabet.base (Script.alphabet.inside v) h
  have z := Script.alphabet.upper v
  rw [Script.letters] at z
  rw [Script.base] at e
  cases l <;> simp only [Lane.offset,Lane.stride] at e <;> omega

theorem blank {rs : List Request} {N i : Nat} (a : i<N)
    (g : ∀r∈rs,i%r.M≠r.z) : (fill N rs)[i]?=some false := by
  have h : rs.find? (fun r => i%r.M == r.z) = none := by
    cases e : rs.find? (fun r => i%r.M == r.z) with
    | none => rfl
    | some r =>
      have a := List.find?_some e
      exact False.elim (g r (List.mem_of_find?_eq_some e) (beq_iff_eq.mp a))
  rw [fill,List.getElem?_ofFn,dif_pos a]
  change some (Track.cell rs i)=_
  rw [Track.cell,h]

theorem low (i : Nat) (h : 0<i) (g : i≤6) : Script.payload[i]?=some false := by
  let a := Script.alphabet
  let c := Script.machine
  have l : i<a.size c := by
    have x := Nat.le_mul_of_pos_right (16*a.B) (a.capacity_pos c)
    have b : a.B=4096 := Script.base
    rw [Alphabet.size];omega
  apply blank (rs:=(a.layout c).requests) l
  intro r e
  obtain ⟨⟨j,v⟩,_,rfl⟩ := List.mem_map.mp e
  exact unused j v i h g

theorem initial : ∃z,Script.payload=true::false::false::false::false::false::false::z := by
  have a : Script.payload[0]?=some true := high _ _
  have b := low 1 (by decide) (by decide)
  have c := low 2 (by decide) (by decide)
  have d := low 3 (by decide) (by decide)
  have e := low 4 (by decide) (by decide)
  have f := low 5 (by decide) (by decide)
  have g := low 6 (by decide) (by decide)
  generalize Script.payload=w at *
  iterate 7
    cases w
    · contradiction
    rename_i x w
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at *
    subst x
  exact ⟨_,rfl⟩

end Rule30.TrackBeacon.Shuffle
