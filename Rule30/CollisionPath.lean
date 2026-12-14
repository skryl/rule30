import Rule30.CollisionBranch

/-!
The first set flag loads a bit. Later records each contain two data
bits and a weight. The selected entry in one record chooses the entry
in the next. Extra time spent on selected ones accumulates an address.
-/
namespace Rule30.Collision.Branch
open Packet Plan.Packed Ruler Cmd
open Chain (Pair quietTape)

def bits (w : List Pair) : List Cmd → Int → Row
  | [],j => Chain.prefixWord w j
  | c::cs,j => fun i =>
    if i < j-width c then bits w cs (j-width c) i else (code c).testBit (i-(j-width c)).toNat

def seed (j : Int) (w : List Pair) (cs : List Cmd) : Row := fun i =>
  if i < j then bits w cs j i else background (i-j)

theorem prepare (j : Int) (w : List Pair) (cs : List Cmd) : Tape (seed j w cs) j w cs := by
  have claim (cs : List Cmd) (j : Int) (x : Row)
      (h : ∀ i<j, x i = bits w cs j i) : Tape x j w cs := by
    induction cs generalizing j with
    | nil =>
      have prior (w : List Pair) (j : Int)
          (h : ∀ i<j, x i = Chain.prefixWord w j i) : Chain.Tape x j w := by
        induction w generalizing j with
        | nil => exact h
        | cons p w ih =>
          constructor
          · intro i hi
            rw [h _ (by omega),Chain.prefixWord];dsimp only;rw [if_neg (by omega),
              show (j-156+↑i-(j-156)).toNat=i by omega]
          apply ih
          intro i hi
          rw [h _ (by omega),Chain.prefixWord];dsimp only;rw [if_pos hi]
      exact prior _ _ h
    | cons c cs ih =>
      constructor
      · intro i hi
        rw [h _ (by omega),bits];dsimp only;rw [if_neg (by omega),
          show (j-↑(width c)+↑i-(j-↑(width c))).toNat=i by omega]
      apply ih
      intro i hi
      rw [h _ (by omega),bits];dsimp only;rw [if_pos hi]
  exact claim cs _ _ (fun i hi => if_pos hi)

theorem cut {x : Row} {j : Int} {w : List Pair} (u v : List Cmd)
    (h : Tape x j w (u++v)) : Tape x (j-cells u) w v := by
  induction u generalizing j with
  | nil => simpa only [cells,Int.natCast_zero,Int.sub_zero] using h
  | cons c cs ih =>
    rw [cells,Int.natCast_add,← Int.sub_sub]
    exact ih h.2

theorem cells_add (u v : List Cmd) : cells (u++v) = cells u+cells v := by
  induction u <;> simp_all [cells,Nat.add_assoc]

theorem tails (j : Int) (w : List Pair) (cs : List Cmd) (i : Int) :
    (i < j-cells cs-156*↑w.length →
      seed j w cs i = background (i-(j-cells cs-156*↑w.length))) ∧
    (j ≤ i → seed j w cs i = background (i-j)) := by
  constructor
  · exact Chain.cut w [] (x:=seed j w cs) (j:=j-cells cs)
      (by rw [List.append_nil];exact cut cs [] (by rw [List.append_nil];exact prepare _ _ _)) i
  · intro a
    rw [seed,if_neg (by omega)]

theorem still (j : Int) (w : List Pair) (cs : List Cmd) (off : quietTape w)
    (rest : Quiet cs) : frame (seed j w cs) 12 = seed j w cs := by
  have cover : Tape (seed j w cs) (j+80) w (arm false::cs) := by
    rw [Tape,width,show j+80-↑(80:Nat)=j by omega]
    refine ⟨?_,prepare _ _ _⟩
    intro i hi
    rw [seed,if_neg (by omega),show j+↑i-j=↑i by omega]
    exact (show ∀ i : Fin 80, (code (arm false)).testBit i.val = background i.val by
      decide +kernel) ⟨i,hi⟩
  funext i
  by_cases lt : i<j
  · exact (cover.safe off (rest.cons rfl)).1 i (by omega)
  have align (t : Nat) (a : Int) (ha : j≤a) :
      frame (seed j w cs) t a = frame background t (a-j) := by
    induction t generalizing a with
    | zero => rw [Ruler.origin,Ruler.origin,seed,if_neg (by omega)]
    | succ t ih =>
      have e (x : Row) (n : Nat) (a : Int) : frame x (n+1) a =
          localRule (frame x n a) (frame x n (a+1)) (frame x n (a+2)) := by
        simp only [frame,run,step];congr 1 <;> congr 1 <;> omega
      rw [e,e,ih _ ha,ih _ (by omega),ih _ (by omega),
        show a+1-j=a-j+1 by omega,show a+2-j=a-j+2 by omega]
  rw [align _ _ (by omega),show 12=12*1 by rfl,Ruler.steady,seed,if_neg lt]

structure Record where
  low : Bool
  high : Bool
  weight : Nat
  deriving DecidableEq, Repr

def Record.read (r : Record) (b : Bool) := if b then r.high else r.low

/-- A record reads one of its two bits and contributes twice its
weight to the address if the chosen bit is one. The last bit supplies
the low-order address digit. -/
def score (d : Bool) : List Record → Nat
  | [] => d.toNat
  | r::rs => (if r.read d then 2*r.weight else 0) + score (r.read d) rs

def limit : List Record → Nat
  | [] => 1
  | r::rs => 2*r.weight + limit rs

theorem score_le (d : Bool) (rs : List Record) : score d rs ≤ limit rs := by
  induction rs generalizing d with
  | nil => cases d <;> decide
  | cons r rs ih =>
    rw [score,limit]
    have h := ih (r.read d)
    split <;> omega

def stage (r : Record) :=
  table r.low r.high :: List.replicate (5*r.weight) lag

def steps (rs : List Record) := rs.flatMap stage

def route (rs : List Record) := steps rs ++ [lag,lag,emit]

def span (rs : List Record) := cells (route rs)

def overhead : List Record → Nat
  | [] => 540
  | r::rs => 216+900*r.weight + overhead rs

theorem route_quiet (rs : List Record) : Quiet (route rs) := by
  induction rs with
  | nil =>
    exact Quiet.cons (Quiet.cons (Quiet.cons (by simp [Quiet]) rfl) rfl) rfl
  | cons r rs ih =>
    have part : Quiet (List.replicate (5*r.weight) lag) := by
      intro c h
      rw [(List.mem_replicate.mp h).2];rfl
    rw [show route (r::rs)=stage r++route rs by simp [route,steps,List.append_assoc]]
    exact (part.cons rfl).append ih

theorem repeated (d : Bool) (n : Nat) (cs : List Cmd) :
    result d (List.replicate n lag++cs) = result d cs ∧
    duration d (List.replicate n lag++cs) =
      (if d then 204*n else 180*n) + duration d cs ∧
    cells (List.replicate n lag++cs)=292*n+cells cs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,result,duration,cells,show out lag d=d by rfl,units,width,ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,by cases d <;> simp <;> omega,by omega⟩

theorem cost (d : Bool) (rs : List Record) :
    result d (route rs)=true ∧ duration d (route rs)=overhead rs+60*score d rs := by
  induction rs generalizing d with
  | nil => cases d <;> decide
  | cons r rs ih =>
    obtain ⟨a,b,_⟩ := repeated (r.read d) (5*r.weight) (route rs)
    rw [show route (r::rs)=table r.low r.high::(List.replicate (5*r.weight) lag++route rs) by
      simp [route,steps,stage,List.append_assoc],result,duration,units,
      show out (table r.low r.high) d=r.read d by rfl,a,b,(ih _).1,(ih _).2,overhead,score]
    exact ⟨rfl,by split <;> omega⟩

theorem route_span (r : Record) (rs : List Record) :
    span (r::rs)=326+1460*r.weight+span rs := by
  rw [span,span,show route (r::rs)=table r.low r.high::(List.replicate (5*r.weight) lag++route rs) by
      simp [route,steps,stage,List.append_assoc],cells,width,(repeated false _ _).2.2]
  omega

/-- Requests are in physical order. The flag and the corresponding
data bit live on disjoint intervals. -/
def requests : List Pair → List Cmd
  | [] => []
  | p::w => requests w ++ [arm p.1,source p.2]

def Dark (u : List Pair) := ∀ p∈u, p.1=false

theorem requests_append (u v : List Pair) : requests (u++v)=requests v++requests u := by
  induction u <;> simp_all [requests,List.append_assoc]

theorem request_cells (u : List Pair) : cells (requests u)=372*u.length := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [requests,cells_add,ih,cells,cells,cells,width,width,List.length_cons];omega

theorem dark {u : List Pair} (h : Dark u) : Quiet (requests u) := by
  induction u with
  | nil => simp [requests,Quiet]
  | cons p u ih =>
    rw [requests,h p (by simp)]
    exact (ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))).append
      (Quiet.cons (Quiet.cons (by simp [Quiet]) rfl) rfl)

theorem through (d : Bool) {u : List Pair} (h : Dark u) (cs : List Cmd) :
    result d (requests u++cs) = result d cs ∧
    duration d (requests u++cs) = 240*u.length + duration d cs := by
  induction u generalizing cs with
  | nil => simp [requests]
  | cons p u ih =>
    rw [requests,List.append_assoc]
    obtain ⟨a,b⟩ := ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)) ([arm p.1,source p.2]++cs)
    rw [a,b,List.length_cons,List.cons_append,List.cons_append,List.nil_append,
      result,result,duration,duration,show out (arm p.1) d=d by rfl,show out (source p.2) d=d by rfl,units,units]
    exact ⟨rfl,by omega⟩

end Rule30.Collision.Branch
