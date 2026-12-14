import Rule30.CollisionAddress

/-!
A fixed station for a list of data bits and a separate list of switch
pairs, all loaded at tick zero. The first jointly true pair selects the
data index. The entire memory suffix is present at the first marker.
-/
namespace Rule30.Collision.Address
open Packet Plan.Packed Ruler
open Chain (Tape Pair on quietTape block seam bound)

def blank : Pair := (false,false)

def mem : List Bool → List Pair
  | [] => []
  | b::u => (false,b) :: List.replicate 7 blank ++ mem u

def request : List Pair → List Pair
  | [] => []
  | p::u => request u ++ List.replicate 4 blank ++ [p]

theorem mem_length (u : List Bool) : (mem u).length = 8*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [mem,ih];omega

theorem request_length (r : List Pair) : (request r).length = 5*r.length := by
  induction r with
  | nil => rfl
  | cons b u ih => simp [request,ih];omega

theorem mem_append (u v : List Bool) : mem (u++v) = mem u++mem v := by
  induction u <;> simp_all [mem,List.append_assoc]

theorem request_append (u v : List Pair) : request (u++v) = request v++request u := by
  induction u <;> simp_all [request,List.append_assoc]

private theorem off_nil : quietTape [] := by simp [quietTape]

private theorem off_cons {p : Pair} {w : List Pair} (a : on p=false) (b : quietTape w) :
    quietTape (p::w) := by
  intro q h
  rcases List.mem_cons.mp h with h|h
  · rwa [h]
  exact b q h

private theorem off_append {u v : List Pair} (a : quietTape u) (b : quietTape v) :
    quietTape (u++v) := by
  intro p h
  exact (List.mem_append.mp h).elim (a p) (b p)

private theorem filler (n : Nat) : quietTape (List.replicate n blank) := by
  intro p h
  have := (List.mem_replicate.mp h).2
  subst p;rfl

theorem mem_off (u : List Bool) : quietTape (mem u) := by
  induction u with
  | nil => exact off_nil
  | cons b u ih =>
    rw [mem,List.cons_append];exact off_cons rfl (off_append (filler _) ih)

theorem request_off {u : List Pair} (off : quietTape u) : quietTape (request u) := by
  induction u with
  | nil => exact off_nil
  | cons p u ih =>
    have a := ih (fun q h => off q (List.mem_cons_of_mem _ h))
    exact off_append (off_append a (filler _)) (off_cons (off p (by simp)) off_nil)

def layout (u : List Bool) (r : List Pair) := blank::(request r++mem u)

/-- Negative sites store the memory, starting with word zero next to
the origin. Requests run toward higher coordinates from the origin. -/
def load (u : List Bool) (r : List Pair) : Row :=
  fun i => Chain.row (layout u r) (bound (mem u)+i)

theorem base (u : List Bool) (r : List Pair) (i : Int) :
    (i < -1248*↑u.length → load u r i = background (1248*↑u.length+i)) ∧
    (156+780*↑r.length ≤ i → load u r i = background (i-(156+780*↑r.length))) := by
  unfold load
  have e : bound (mem u) = 1248*↑u.length := by rw [bound,mem_length];omega
  have d : bound (layout u r) = 156+780*↑r.length+1248*↑u.length := by
    simp only [bound,layout,List.length_cons,List.length_append,request_length,mem_length];omega
  rw [e]
  constructor
  · exact fun h => Chain.left _ _ (by omega)
  intro h
  rw [Chain.right _ _ (by omega),show 1248*↑u.length+i-bound (layout u r)=
      i-(156+780*↑r.length) by omega]

private theorem shiftTape {x : Row} {j : Int} {w : List Pair}
    (h : Tape x j w) (a : Int) : Tape (fun i => x (a+i)) (j-a) w := by
  rw [show j-a=j+(-a) by omega]
  apply h.shift
  intro i _
  congr 1;omega

theorem memory (u : List Bool) (r : List Pair) : Tape (load u r) 0 (mem u) := by
  let rs := blank :: request r
  have h := Chain.cut rs (mem u) (Chain.prepared (layout u r))
  have e := shiftTape h (bound (mem u))
  rw [show bound (layout u r)-156*↑rs.length-bound (mem u)=0 by
    simp only [bound,layout,rs,List.length_cons,List.length_append];omega] at e
  exact e

theorem board (u : List Bool) (r : List Pair) :
    Tape (load u r) (156+780*↑r.length) (layout u r) := by
  have e := shiftTape (Chain.prepared (layout u r)) (bound (mem u))
  rw [show bound (layout u r)-bound (mem u)=156+780*↑r.length by
    simp only [bound,layout,List.length_cons,List.length_append,request_length];omega] at e
  exact e

theorem switch (u : List Bool) (a b : List Pair) (p : Pair) :
    Has (load u (a++p::b)) (780*↑a.length) 156 (block p) ∧
      Tape (load u (a++p::b)) (780*↑a.length) (request a++mem u) := by
  let v := blank :: (request b ++ List.replicate 4 blank)
  let w := request a ++ mem u
  have eq : layout u (a++p::b) = v++p::w := by
    simp [layout,v,w,request_append,request,List.append_assoc]
  have at0 : bound w - bound (mem u) = 780*↑a.length := by
    simp only [bound,w,List.length_append,request_length];omega
  unfold load
  rw [eq,← at0]
  have h := Chain.split v w p
  refine ⟨?_,shiftTape h.2 _⟩
  intro i hi
  rw [h.1 i hi]
  congr 1;omega

theorem address (u : List Bool) (r : List Pair) (d : Bool) (v : List Bool) :
    Has (load (u++d::v) r) (-1248*↑u.length-156) 156 (block (false,d)) := by
  have h := Chain.cut (mem u) (mem (d::v)) (j:=0) (x:=load (u++d::v) r)
    (by rw [← mem_append];exact memory _ _)
  rw [mem,List.cons_append,mem_length,show (0:Int)-156*↑(8*u.length) = -1248*↑u.length by omega] at h
  exact h.1

/-- Tick of the first marker given the address index. -/
def tick (k : Nat) := 12+1248*k

theorem selected (u v : List Bool) (a b : List Pair) {p : Pair} (off : quietTape a)
    (hot : on p=true) (index : u.length=a.length) :
    let x := load (u++v) (a++p::b)
    FirstAt x 12 (tick a.length) ∧ Tape (run x (tick a.length)) 12 (mem v) := by
  obtain ⟨h,r⟩ := switch (u++v) a b p
  have target := off_append (request_off off) (mem_off (u++v))
  have enough : 13*a.length ≤ (request a++mem (u++v)).length := by
    rw [List.length_append,request_length,mem_length,List.length_append];omega
  obtain ⟨after,hit⟩ := read_tape r target hot h _ enough
  have past : (request a++mem (u++v)).drop (13*a.length) = mem v := by
    rw [mem_append,← List.append_assoc,
      show 13*a.length=(request a++mem u).length by rw [List.length_append,request_length,mem_length];omega,
      List.drop_left]
  have at0 : 780*(a.length:Int)+12-60*↑(13*a.length)=(12:Int) := by omega
  have clock : 12+96*(13*a.length)=tick a.length := by unfold tick;omega
  rw [clock,at0,past] at after
  rw [clock,at0] at hit
  exact ⟨hit,after⟩


private theorem shifted (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (fun k => x (j+k)) t i = run x t (j+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,Rule30.step,ih]
    congr 1 <;> congr 1 <;> omega

/-- With no active request, the station never sees a marker. -/
theorem idle (u : List Bool) (r : List Pair) (off : quietTape r) (t : Nat) :
    ¬ alarm (run (load u r) t) 12 := by
  have q : quietTape (layout u r) := off_cons rfl (off_append (request_off off) (mem_off u))
  have still : frame (load u r) 12 = load u r := by
    funext i
    unfold load;rw [frame,shifted,← Int.add_assoc,← frame,Chain.quiet q]
  have reduce (s : Nat) : frame (load u r) s = frame (load u r) (s%12) := by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases lt : s < 12
      · rw [Nat.mod_eq_of_lt lt]
      rw [show s=12+(s-12) by omega,add,still,ih _ (by omega),
        show (12+(s-12))%12=(s-12)%12 by omega]
  intro hit
  apply clean (board u r) q (t%12) (12-↑t+↑(t%12)) (by omega)
  intro i hi
  have e : (0x8710:Nat).testBit i = frame (load u r) t (12-↑t+↑i) := by
    rw [hit i hi,frame,show (12:Int)-↑t+↑i+↑t=12+↑i by omega]
  rw [e,reduce,frame,show (12:Int)-↑t+↑i+↑(t%12)=12-↑t+↑(t%12)+↑i by omega]

private def paired (d : Bool) := join 1 156 (block (false,d)) 0x8710

private def triplet (d : Bool) := 1+2*d.toNat

private theorem read_check : ∀ d : Bool,
    let wire := Weighted.chunk 172 (paired d) 27
    46 ≤ wire.1 ∧ agree 3 (evolve wire.2 1 >>> 41) (triplet d) = true := by
  decide +kernel

/-- One input copy moves from −102 to −20. Its computed complement
then controls the next update at the same physical site. -/
theorem sense {y : Row} {d : Bool} {w : List Pair}
    (h : Tape y 12 ((false,d)::w)) (marker : alarm y 12) :
    y (-110) = d ∧ y (-102) = (!d) ∧
      run y 82 (-21) = true ∧ run y 82 (-20) = d ∧ run y 82 (-19) = false ∧
      run y 83 (-20) = (!d) := by
  have tape : Has y (-144) 156 (block (false,d)) := h.1
  have v : Has y (-144) 172 (paired d) := tape.append (m:=16) (b:=0x8710) marker
  have check := read_check d
  have u := Weighted.chunk_sound v 27 (by have := check.1;omega)
  have a := u.after (m:=44) 1 (by have := check.1;omega)
  have here (i : Nat) (hi : i<3) :
      (triplet d).testBit i = run y 82 (-21+i) := by
    have e := congrArg (fun k => Nat.testBit k i) (beq_iff_eq.mp check.2)
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,ones_bit,hi,decide_true,
      Bool.and_true] at e
    rw [← e,a _ (by omega),← run_add]
    congr 1 <;> omega
  have first : y (-110)=d := by
    have z := tape 34 (by decide)
    have c : (block (false,d)).testBit 34=d := (show ∀ d : Bool, (block (false,d)).testBit 34=d by decide +kernel) d
    exact z.symm.trans c
  have second : y (-102)=(!d) := by
    have z := tape 42 (by decide)
    have c : (block (false,d)).testBit 42=(!d) := (show ∀ d : Bool, (block (false,d)).testBit 42=(!d) by decide +kernel) d
    exact z.symm.trans c
  have a : run y 82 (-21) = true :=
    (here 0 (by decide)).symm.trans (by cases d <;> rfl)
  have b : run y 82 (-20) = d :=
    (here 1 (by decide)).symm.trans (by cases d <;> rfl)
  have c : run y 82 (-19) = false :=
    (here 2 (by decide)).symm.trans (by cases d <;> rfl)
  refine ⟨first,second,a,b,c,?_⟩
  change localRule (run y 82 (-21)) (run y 82 (-20)) (run y 82 (-19)) = _
  rw [a,b,c]
  cases d <;> rfl

/-- Without the marker an inactive neighbor gives zero at the same tap
for either data value. -/
theorem without {y : Row} {d : Bool} {q : Pair}
    (word : Has y (-144) 156 (block (false,d))) (neighbor : Has y 12 156 (block q))
    (off : on q = false) : run y 82 (-20) = false := by
  have e := ((word.append neighbor).after (m:=43) 82 (by decide)) 42 (by decide)
  have z : ∀ d : Bool, ∀ q : Pair, on q=false →
      (evolve (join 1 156 (block (false,d)) (block q)) 82).testBit 42 = false := by
    intro d q;rcases q with ⟨a,b⟩;decide +revert +kernel
  exact e.symm.trans (z d q off)

/-- The bit in the selected memory word is read at a fixed location
after a fixed delay from the first alarm. A second bit reads that write. -/
theorem lookup (u v : List Bool) (d : Bool) (a b : List Pair) {p : Pair}
    (off : quietTape a) (hot : on p=true) (index : u.length=a.length) :
    let x := load (u++d::v) (a++p::b)
    let t := tick a.length
    FirstAt x 12 t ∧ run x t (-110) = d ∧ run x t (-102) = (!d) ∧
      run x (t+82) (-21) = true ∧ run x (t+82) (-20) = d ∧
      run x (t+82) (-19) = false ∧ run x (t+83) (-20) = (!d) := by
  obtain ⟨first,rem⟩ := selected u (d::v) a b off hot index
  rw [mem,List.cons_append] at rem
  dsimp only
  rw [run_add _ _ 82,run_add _ _ 83]
  exact ⟨first,sense rem first.1⟩

end Rule30.Collision.Address
