import Rule30.HiddenTileUnequal

/-!
Literal packet placement. Each threshold input bit controls just
one interval of 8,280 cells. The two possible words on an interval
are fixed independently of position, threshold, length and context.
-/
namespace Rule30.HiddenTile.Balance
open Pace

theorem path_append (u v : List Bool) : path (u++v)=path u++path v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,path,ih,List.append_assoc]

theorem payload_append (u v : List Bool) : payload (u++v)=payload u++payload v := by
  unfold payload ten
  rw [List.flatMap_append,path_append]

theorem spanOf (w : List Bool) :
    width (payload w)=8280*w.length ∧ offset (payload w)%17=0 := by
  have g := shape w 0
  rw [part,blanks,List.replicate_zero,List.append_nil] at g
  exact ⟨by omega,g.2.2⟩

theorem strip {x : Row} {j : Int} {p : Nat} {bs r : List Piece}
    (h : Cold x j p (bs++r)) : Strip x (j-↑(width bs)) (width bs) (image p bs) := by
  induction bs generalizing j p with
  | nil => intro i hi;rw [width] at hi;omega
  | cons b bs ih =>
    rw [List.cons_append,Cold] at h
    rw [width,image,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega,
      Nat.add_comm (span b)]
    exact join (ih h.2) h.1 (small _ _)

def rest (k : Nat) := blanks (17*k)++tail
def position (k n r : Nat) := launch k n-8280*↑r
def block (b : Bool) := image 0 (payload [b])

theorem suffix (k : Nat) (u v : List Bool) :
    Cold (raw k (u++v)) (position k (u++v).length u.length) 0 (payload v++rest k) := by
  have g := (installed k (u++v)).1
  rw [pieces,line,part,payload_append,List.append_assoc,List.append_assoc] at g
  have z := g.endOf
  rw [(spanOf _).1,show launch k (u++v).length-↑(8280*u.length)=
    position k (u++v).length u.length by unfold position;omega] at z
  exact z.phase_eq (by have := (spanOf u).2;omega)

theorem packet (k : Nat) (u v : List Bool) (b : Bool) :
    Strip ((code k).row (u++b::v))
      (position k (u++b::v).length (u.length+1)) 8280 (block b) := by
  have z := suffix k u (b::v)
  rw [show payload (b::v)=payload [b]++payload v from payload_append [b] v,
    List.append_assoc] at z
  have h := strip z
  rw [(spanOf [b]).1,show [b].length=1 by rfl,show position k (u++b::v).length u.length-
    ↑((8280:Nat)*1)=position k (u++b::v).length (u.length+1) by unfold position;omega] at h
  rw [encoded]
  intro i hi
  rw [board,if_neg (by
    unfold position launch;rw [List.length_append,List.length_cons];omega)]
  exact h i hi

theorem above (k : Nat) (u v : List Bool) (i : Int)
    (hi : position k (u++v).length u.length≤i) :
    (code k).row (u++v) i=
      if i<launch k (u++v).length then
        (image 0 (payload u)).testBit (i-position k (u++v).length u.length).toNat
      else if i<launch k (u++v).length+234 then
        (initial false).testBit (i-launch k (u++v).length).toNat
      else lane false 0 (i-launch k (u++v).length) := by
  rw [encoded,board,if_neg (by
    unfold position launch at hi;rw [List.length_append] at *;omega)]
  split
  · rename_i l
    have g := (installed k (u++v)).1
    rw [pieces,line,part,payload_append,List.append_assoc,List.append_assoc] at g
    have z := strip g
    rw [(spanOf u).1,show launch k (u++v).length-↑(8280*u.length)=
      position k (u++v).length u.length by unfold position;omega] at z
    have h := z (i-position k (u++v).length u.length).toNat (by unfold position at *;omega)
    rwa [show position k (u++v).length u.length+
      ↑(i-position k (u++v).length u.length).toNat=i by omega] at h
  rename_i h
  dsimp [raw];rw [if_neg h]

theorem below (k : Nat) (u v : List Bool) (i : Int)
    (hi : i<position k (u++v).length u.length) :
    (code k).row (u++v) i=
      if i<port k (u++v).length then
        Station.rewind 0 (time k (u++v).length) (port k (u++v).length-i-1).toNat
      else (image 0 (payload v++rest k)).testBit (i-(port k (u++v).length-76)).toNat := by
  rw [encoded,board]
  split
  · rfl
  rename_i g
  have f := suffix k u v
  have z := strip (r:=[]) (by rw [List.append_nil];exact f :
    Cold (raw k (u++v)) (position k (u++v).length u.length) 0 ((payload v++rest k)++[]))
  have l : position k (u++v).length u.length-↑(width (payload v++rest k))=
      port k (u++v).length-76 := by
    rw [width_append,(spanOf _).1,rest,width_append,(plain _).1,show width tail=234 by decide]
    unfold position launch;rw [List.length_append];omega
  rw [l] at z
  have y := z (i-(port k (u++v).length-76)).toNat (by omega)
  rwa [show port k (u++v).length-76+↑(i-(port k (u++v).length-76)).toNat=i by omega] at y

theorem replace (k : Nat) (u v : List Bool) (b : Bool) (i : Int) :
    let j := position k (u++b::v).length (u.length+1)
    (code k).row (u++b::v) i=
      if j≤i ∧ i<j+8280 then (block b).testBit (i-j).toNat
      else (code k).row (u++false::v) i := by
  dsimp only
  let j := position k (u++b::v).length (u.length+1)
  by_cases l : j≤i ∧ i<j+8280
  · rw [if_pos l]
    have z := packet k u v b (i-j).toNat (by omega)
    rwa [show position k (u++b::v).length (u.length+1)+↑(i-j).toNat=i by unfold j at *;omega] at z
  rw [if_neg l]
  by_cases h : i<j
  · have s (a : Bool) := below k (u++[a]) v i (by
      unfold j at h;simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
      rw [show u.length+(0+1)+v.length=u.length+(v.length+1) by omega];unfold position at *;omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at s
    rw [s b,s false]
    simp only [List.length_append,List.length_cons]
  have s (a : Bool) := above k u (a::v) i (by
    unfold j at *;simp only [List.length_append,List.length_cons] at *;unfold position at *;omega)
  rw [s b,s false]
  simp only [List.length_append,List.length_cons]

/-- Everything outside the input packet array agrees for fixed length and threshold. -/
theorem fixed (k : Nat) (u v : List Bool) (l : u.length=v.length) (i : Int)
    (out : i<position k u.length u.length ∨ launch k u.length≤i) :
    (code k).row u i=(code k).row v i := by
  rcases out with out|out
  · have a := below k u [] i (by simpa using out)
    have b := below k v [] i (by simpa only [List.append_nil,←l] using out)
    simp only [List.append_nil,←l] at a b
    exact a.trans b.symm
  have a := above k [] u i (by simpa [position] using out)
  have b := above k [] v i (by simpa [position,←l] using out)
  simp only [List.nil_append,←l] at a b
  exact a.trans b.symm

/-- Packet number r*n+c holds just the XOR at source indices r and c. -/
theorem pairPacket (w : List Bool) (r c : Nat) (hr : r<w.length) (hc : c<w.length) :
    let n := w.length*w.length
    Strip (nonzero.row w) (position ((n+1)/2) n (r*w.length+c+1))
      8280 (block (w[r] ^^ w[c])) := by
  let f := fun b => w[r] ^^ b
  let u := pairs (w.take r) w++(w.take c).map f
  let v := (w.drop (c+1)).map f++pairs (w.drop (r+1)) w
  have row : pairs w w=pairs (w.take r) w++(w.map f++pairs (w.drop (r+1)) w) := by
    have h := List.take_append_drop r w
    rw [List.drop_eq_getElem_cons hr] at h
    calc
      pairs w w=pairs (w.take r++w[r]::w.drop (r+1)) w := congrArg (fun z => pairs z w) h.symm
      _ = _ := by rw [pairs,List.flatMap_append,List.flatMap_cons];rfl
  have line : w.map f=(w.take c).map f++(w[r] ^^ w[c])::(w.drop (c+1)).map f := by
    have h := List.take_append_drop c w
    rw [List.drop_eq_getElem_cons hc] at h
    have z := congrArg (List.map f) h.symm
    rw [List.map_append,List.map_cons] at z
    exact z
  have eq : pairs w w=u++(w[r] ^^ w[c])::v := by
    rw [row,line];simp only [u,v,List.append_assoc,List.cons_append]
  have len : u.length=r*w.length+c := by
    unfold u
    rw [List.length_append,pairSize,List.length_map,List.length_take_of_le (Nat.le_of_lt hr),
      List.length_take_of_le (Nat.le_of_lt hc)]
  have p := packet ((w.length*w.length+1)/2) u v (w[r] ^^ w[c])
  rw [←eq,pairSize,len] at p
  change Strip ((code (((pairs w w).length+1)/2)).row (pairs w w)) _ _ _
  rw [pairSize]
  exact p

theorem pairFixed (u v : List Bool) (l : u.length=v.length) (i : Int)
    (out : let n := u.length*u.length
           i<position ((n+1)/2) n n ∨ launch ((n+1)/2) n≤i) :
    nonzero.row u i=nonzero.row v i := by
  change (code (((pairs u u).length+1)/2)).row (pairs u u) i=
    (code (((pairs v v).length+1)/2)).row (pairs v v) i
  have p : (pairs u u).length=(pairs v v).length := by rw [pairSize,pairSize,l]
  rw [←p]
  apply fixed _ _ _ p
  rw [pairSize]
  exact out

end Rule30.HiddenTile.Balance
