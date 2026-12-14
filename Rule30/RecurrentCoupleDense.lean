import Rule30.RecurrentCoupleTape

/-!
A linear-size initial row. Stored triples have pitch 128 and start
at offset 512. No long trajectory has to be precomputed to load
this row. Each complete triple controls its own XOR gate on every
later pass, while a separate last pair drives the growing part.
-/
namespace Rule30.Recurrent.Couple

def loc (i : Nat) : Int := 512+128*(i:Int)
def block (p : Pair) (v : Bool) : Row :=
  fun j => if j=16 then v else input p j

def dense (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool) : Row := fun j =>
  if j < 512 then input p j
  else
    let k := (j-512).toNat/128
    if k < n then block (d k) (v k) (j-loc k) else false

def aligned (x : Row) (n : Nat) : Row := fun i => x (i+displacement n)
def portion (x : Row) (i : Nat) : Row := fun j => x (loc i+j)

theorem dense_left (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (j : Int) (lo : j < -278) : dense p n d v j = tail j := by
  rw [dense,if_pos (by omega),negative _ _ lo]

theorem dense_right (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (j : Int) (hi : loc n ≤ j) : dense p n d v j = false := by
  unfold loc at hi
  simp [dense,show ¬ j < 512 by omega,show ¬ (j-512).toNat/128 < n by omega]

theorem load_dense (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (i : Nat) (lt : i < n) (j : Int) (lo : 0 ≤ j) (hi : j < 128) :
    portion (dense p n d v) i j = block (d i) (v i) j := by
  have eq : (loc i+j-512).toNat/128 = i := by unfold loc;omega
  simp only [portion,dense,if_neg (by unfold loc;omega : ¬loc i+j < 512),eq,if_pos lt]
  rw [show loc i+j-loc i=j by omega]

theorem raw_dense (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (i : Nat) (lt : i < n) :
    let y := portion (dense p n d v) i
    pair y 69 = d i ∧ y 16 = v i ∧ Ruler.frame y 37 16 = (v i ^^ law (d i)) := by
  let y := portion (dense p n d v) i
  have eq (j : Int) (lo : 16 < j) (hi : j < 128) : y j = input (d i) j := by
    rw [show y = portion (dense p n d v) i by rfl,load_dense _ _ _ _ _ lt j (by omega) hi,
      block,if_neg (by omega)]
  have r : y 16 = v i := by
    unfold y
    rw [load_dense _ _ _ _ _ lt _ (by decide) (by decide),block,if_pos rfl]
  have w : pair y 69 = d i := by
    rw [pair,eq _ (by decide) (by decide),eq _ (by decide) (by decide)]
    exact independent _
  refine ⟨w,r,?_⟩
  have a : Ruler.frame (input (d i)) 37 16 = !(law (d i)) := by
    have h := (begin (d i)).alarm
    rw [independent] at h
    exact h
  have c : input (d i) 16 = true := (begin (d i)).preset
  change Ruler.frame y 37 16 = _
  rw [front y (input (d i)) _ (fun j l h => eq j l (by omega)),a,r,c]
  cases law (d i) <;> cases v i <;> rfl

theorem spare (n : Nat) : loc n ≤ 864+displacement n := by
  have grow (m : Nat) : 128*m ≤ turns m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => have := growth m;omega
  have := grow (2*n)
  change 512+128*(n:Int) ≤ 864+19*(turns (2*n):Int)
  omega

theorem align_eq (x : Row) (n : Nat) : localRow (aligned x n) (2*n) = x := by
  funext j
  rw [localRow,zoom,aligned,displacement,Int.sub_add_cancel]

theorem ready_dense (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool) :
    let x := aligned (dense p n d v) n
    Shield (localRow x (2*n)) (route (2*n)) ∧
    record x (2*n) = p ∧ Line.Blank x := by
  dsimp only
  have u (j : Int) (hi : j ≤ 400) : dense p n d v j = input p j := if_pos (by omega)
  rw [record,align_eq,even,stored_eq u,independent]
  refine ⟨⟨_,begin p,u⟩,rfl,?_⟩
  intro j hi
  have := spare n
  exact dense_right _ _ _ _ _ (by omega)

theorem all_dense (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (r i : Nat) (lt : i < n) :
    let y := Ruler.frame (dense p n d v) (timeAt n r)
    pair y (loc i+69) = d i ∧ y (loc i+16) = v i ∧
    Ruler.frame y 37 (loc i+16) = (v i ^^ law (d i)) := by
  have q := (ready_dense p n d v).2.2
  let y := Ruler.frame (dense p n d v) (timeAt n r)
  have eq (j : Int) (lo : 0 ≤ j) : y j = dense p n d v j := by
    have f := shift (aligned (dense p n d v) n) n r
    rw [align_eq] at f
    rw [show y = _ from f,localRow,zoom,persistent q _ _ _ (by omega),
      aligned,displacement,Int.sub_add_cancel]
  have h := raw_dense p n d v i lt
  unfold portion at h
  have z : Ruler.frame y 37 (loc i+16) = Ruler.frame (fun j => dense p n d v (loc i+j)) 37 16 := by
    rw [show (fun j => dense p n d v (loc i+j)) = fun j => dense p n d v (j-(-loc i)) by
      funext j;congr 1;omega,Line.translated_right,show 16- -loc i=loc i+16 by omega]
    exact Ruler.same eq _ _ (by unfold loc;omega)
  change pair y _ = _ ∧ y _ = _ ∧ Ruler.frame y _ _ = _
  rw [pair,eq _ (by unfold loc;omega),eq _ (by unfold loc;omega),
    eq _ (by unfold loc;omega),z,show loc i+69+1=loc i+(69+1) by omega]
  exact h

theorem dense_extend (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool) (r k : Nat) (le : k ≤ r) :
    let y := Ruler.frame (dense p n d v) (timeAt n r)
    let q := state p k
    pair y (spot n (2*n+k)) = q ∧ Ruler.frame y 37 (receiver n (2*n+k)) = !(law q) := by
  let x := aligned (dense p n d v) n
  have b := ready_dense p n d v
  have align : dense p n d v = localRow x (2*n) := (align_eq _ _).symm
  have a := advances b.1 k
  rw [b.2.1] at a
  have u := a.1.readable.report
  change Ruler.frame (localRow (advanceMany x (2*n) k) (2*n+k)) 37 _ =
    !(law (record (advanceMany x (2*n) k) (2*n+k))) at u
  rw [a.2] at u
  unfold localRow zoom at u
  rw [Line.translated_right] at u
  have clear (t : Nat) : Line.Blank (advanceMany x (2*n) t) := by
    induction t with
    | zero => exact b.2.2
    | succ t ih => exact ih.future _
  obtain ⟨t,eq⟩ : ∃ t, r=k+t := ⟨r-k,by omega⟩
  dsimp only
  rw [align,shift,spots,eq,nested,stable (clear k) _ _ _ (Nat.le_refl _),a.2,receiver]
  refine ⟨rfl,?_⟩
  unfold localRow zoom
  rw [Line.translated_right,displacement,Int.add_sub_cancel]
  have := read_bounds (route (2*n+k))
  refine Eq.trans ?_ u
  apply Ruler.same (a:=far (2*n+k)) _ _ _ (Int.le_refl _)
  intro j lo
  exact persistent (clear k) _ _ _ (by unfold far at lo;omega)

theorem template (p q : Pair) (n : Nat) (d f : Nat → Pair) (v u : Nat → Bool)
    (j : Int) (a : j ≠ 69) (b : j ≠ 70)
    (h : ∀ i < n, j ≠ loc i+16 ∧ j ≠ loc i+69 ∧ j ≠ loc i+70) :
    dense p n d v j = dense q n f u j := by
  unfold dense
  by_cases lo : j < 512
  · rw [if_pos lo,if_pos lo,except p j a b,except q j a b]
  simp only [if_neg lo]
  let i := (j-512).toNat/128
  by_cases lt : i < n
  · have := h i lt
    change (if i < n then block (d i) (v i) (j-loc i) else false) = (if i < n then block (f i) (u i) (j-loc i) else false)
    rw [if_pos lt,if_pos lt,block,block,if_neg (by omega),if_neg (by omega),
      except (d i) _ (by omega) (by omega),except (f i) _ (by omega) (by omega)]
  · rw [if_neg lt,if_neg lt]

theorem schedule (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (s : Schedule) (i : Nat) :
    let z := running (dense p n d v) s i
    Shield z (route i) ∧ stored z (route i) = state p i ∧
    Ruler.frame z (24-stage (route i)) 38 = law (state p i) := by
  dsimp only
  induction i with
  | zero =>
    have c (j : Int) (hj : j ≤ 400) : dense p n d v j = input p j := if_pos (by omega)
    have a : Shield (dense p n d v) false := ⟨_,begin p,c⟩
    rw [first_run,route,state,stored_eq c,independent,a.readable.read,stored_eq c,independent]
    exact ⟨a,rfl,rfl⟩
  | succ i ih =>
    have b := ih.1.next false (s.good i)
    rw [Bool.xor_false,ih.2.1,← next_run,← route,← state] at b
    rw [b.1.shield.readable.read,b.2]
    exact ⟨b.1.shield,rfl,rfl⟩

end Rule30.Recurrent.Couple
