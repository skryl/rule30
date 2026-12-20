import Rule30.BobbinRelayCounter
import Rule30.BobbinRelayPages

/-!
A three-bit serial verifier. The previous decrement bit stays live
through every losing proposal. Register 5 is a transient success at
a test boundary. Registers 2, 3 and 6 hold a completed answer.
Register 4 remains unavailable until the separate stage release.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path Atom history beginAt read)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home.Serial (Codebook)
set_option Elab.async false

variable {m j : Nat} {v : Atom m → Bool} {d : Proposal m} {b : Bool} {i : Value}

def ready (b : Bool) : Value := if b then 1 else 0
def won : Result → Value
  | .low => 2
  | .high => 3
  | .bell => 6

def launch (b : Bool) : Map := fun i => if i=ready b then 5 else i
def query (b ans : Bool) : Map := fun i => if i=5 ∧ ans=false then ready b else i
def record (r : Result) : Map := fun i => if i=5 then won r else i

def checks (v : Atom m → Bool) (b : Bool) (xs : List (Atom m)) : Codebook :=
  xs.map (fun a => query b (v a))
def attempt (v : Atom m → Bool) (d : Proposal m) : Codebook :=
  launch d.need :: checks v d.need d.strip
def block (v : Atom m → Bool) (d : Proposal m) : Codebook :=
  attempt v d ++ [record d.out]
def trial (q : Label m) (w : Path m) := build (beginAt q) w
def scan (q : Label m) (v : Atom m → Bool) (ws : List (Path m)) : Codebook :=
  ws.flatMap fun w => block v (trial q w)

instance (v : Atom m → Bool) (b : Bool) (d : Proposal m) : Decidable (OK v b d) := by
  unfold OK
  infer_instance

theorem join (u z : Codebook) (i : Value) :
    eval (u++z) i=eval z (eval u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons f u ih => exact ih _

theorem checks_fixed (v : Atom m → Bool) (b : Bool) (xs : List (Atom m)) (e : i≠5) :
    eval (checks v b xs) i=i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change eval (checks v b xs) (query b (v a) i)=i
    rw [show query b (v a) i=i by simp [query,e],ih]

theorem checks_result (v : Atom m → Bool) (b : Bool) (xs : List (Atom m)) :
    eval (checks v b xs) 5=if xs.all v then 5 else ready b := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change eval (checks v b xs) (query b (v a) 5)=_
    cases e : v a with
    | true => simp [query,List.all_cons,e,ih]
    | false => simp [query,List.all_cons,e,checks_fixed (i:=ready b) _ _ _
        (by cases b <;> decide)]

theorem attempted (v : Atom m → Bool) (d : Proposal m) (b : Bool) :
    eval (attempt v d) (ready b)=if OK v b d then 5 else ready b := by
  rw [attempt,eval,launch]
  by_cases e : d.need=b
  · simp only [e,↓reduceIte,checks_result,OK,true_and]
  have h : ready b≠ready d.need := by
    generalize d.need=u at *
    cases b <;> cases u <;> simp_all [ready]
  rw [if_neg h,checks_fixed _ _ _ (by cases b <;> decide),if_neg (fun a => e a.1)]

theorem result (v : Atom m → Bool) (d : Proposal m) (b : Bool) :
    eval (block v d) (ready b)=if OK v b d then won d.out else ready b := by
  rw [block,join,attempted]
  split <;> cases b <;> rfl

theorem preserved (v : Atom m → Bool) (d : Proposal m) (r : Result) :
    eval (attempt v d) (won r)=won r ∧ eval (block v d) (won r)=won r := by
  have h : launch d.need (won r)=won r := by generalize d.need=b; cases b <;> cases r <;> rfl
  have u : eval (attempt v d) (won r)=won r := by
    rw [attempt,eval,h,checks_fixed _ _ _ (by cases r <;> decide)]
  rw [block,join,u]
  cases r <;> exact ⟨rfl,rfl⟩

theorem stable (q : Label m) (v : Atom m → Bool) (ws : List (Path m)) (r : Result) :
    eval (scan q v ws) (won r)=won r := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change eval (block v (trial q a) ++ scan q v ws) (won r)=_
    rw [join,(preserved _ _ _).2,ih]

theorem rejected (q : Label m) (v : Atom m → Bool) (ws : List (Path m))
    (h : ∀w∈ws,¬OK v b (trial q w)) : eval (scan q v ws) (ready b)=ready b := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change eval (block v (trial q a) ++ scan q v ws) (ready b)=_
    rw [join,result,if_neg (h a (List.mem_cons_self ..)),ih (fun w l => h w (by simp [l]))]

theorem unique (q : Label m) (v : Atom m → Bool) (ws : List (Path m))
    (w : Path m) (a : w∈ws) (h : ∀z∈ws, OK v b (trial q z) ↔ z=w) :
    eval (scan q v ws) (ready b)=won (trial q w).out := by
  induction ws with
  | nil => contradiction
  | cons c ws ih =>
    change eval (block v (trial q c) ++ scan q v ws) (ready b)=_
    simp only [join,result,h c (List.mem_cons_self ..)]
    by_cases e : c=w
    · rw [if_pos e,e,stable]
    rw [if_neg e]
    exact ih ((List.mem_cons.mp a).resolve_left (Ne.symm e)) (fun z l => h z (by simp [l]))

def proposals (q : Label m) (j : Nat) := Reach.Pool.pool q (j+1)
def readout (p : Table m) (s : State m) := read p s.x s.y

theorem match_iff (p : Table m) (s : State m) (w : Path m) (a : w∈proposals s.pc j) :
    OK (readout p s) (before p s j).bit (trial s.pc w) ↔ w=history p s (j+1) :=
  valid p (by simp [Paths.Realizes,beginAt]) (Reach.Pool.sound a).1

theorem verified (p : Table m) (s : State m) (j : Nat) :
    eval (scan s.pc (readout p s) (proposals s.pc j)) (ready (before p s j).bit)=
      won (actual p s j) := by
  rw [proposals,unique _ _ _ _ (Reach.Pool.member_history p s (j+1)) (match_iff p s),trial,selected]

end Rule30.ForwardLoom.Bobbin.Relay.Counter
