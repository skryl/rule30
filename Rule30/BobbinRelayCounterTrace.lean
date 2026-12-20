import Rule30.BobbinRelayCounterAlarm

/-!
At each instruction stage one and only one scheduled pair of raw
cells identifies the winning path. This is a diagnostic read. The
all-tick alarm does not inspect the path or compare these cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path Atom history)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook)
set_option Elab.async false

variable {m j h : Nat} {q : Label m} {v : Atom m → Bool} {b : Bool}
  {p : Table m} {s : State m} {a z : List (Path m)} {w : Path m}

def lead (q : Label m) (v : Atom m → Bool) (j : Nat) (a : List (Path m)) (w : Path m) :=
  stages q v j ++ (reset::Pages.swap::intake::(scan q v a ++ attempt v (trial q w)))
def visit (q : Label m) (j : Nat) (a : List (Path m)) (w : Path m) :=
  period*(lead q (fun _ => false) j a w).length
def seen (x : Row) := x 4=true ∧ x 7=true
abbrev success (i : Value) := i.val.testBit 2=true ∧ i.val.testBit 0=true

theorem range (q : Label m) (v : Atom m → Bool) (a : List (Path m)) (b : Bool) :
    eval (scan q v a) (ready b)=ready b ∨ ∃r,eval (scan q v a) (ready b)=won r := by
  induction a with
  | nil => exact .inl rfl
  | cons w a ih =>
    have e : scan q v (w::a)=block v (trial q w) ++ scan q v a := rfl
    rw [e,join,result]
    split
    · exact .inr ⟨_,stable _ _ _ _⟩
    exact ih

theorem active (p : Table m) (s : State m) (e : proposals s.pc j=a++w::z) :
    success (eval (lead s.pc (readout p s) j a w) (mark .low)) ↔ w=history p s (j+1) := by
  have c : w∈proposals s.pc j := by rw [e];simp
  rw [lead,join,done,eval,prime,eval,Pages.pair,eval,enter,join]
  by_cases u : w=history p s (j+1)
  · have n : (a++w::z).Nodup := e ▸ Reach.Pool.distinct s.pc (j+1)
    have r (y : Path m) (l : y∈a) : ¬ OK (readout p s) (before p s j).bit (trial s.pc y) := by
      rw [match_iff p s y (j:=j) (by rw [e];exact List.mem_append_left _ l),←u]
      exact (List.pairwise_append.mp n).2.2 y l w (List.mem_cons_self ..)
    rw [rejected _ _ _ r,attempted,if_pos ((match_iff p s w c).mpr u)]
    exact iff_of_true (by decide) u
  apply iff_of_false _ u
  rcases range s.pc (readout p s) a (before p s j).bit with g|⟨r,g⟩
  · rw [g,attempted,if_neg (fun l => u ((match_iff p s w c).mp l))]
    generalize (before p s j).bit=d
    cases d <;> decide
  rw [g,(preserved _ _ _).1]
  cases r <;> decide

theorem length (q : Label m) (v : Atom m → Bool) (j : Nat) (a : List (Path m)) (w : Path m) :
    period*(lead q v j a w).length=visit q j a w := by
  simp only [visit,lead,List.length_append,List.length_cons,timing,
    scan_length q v (fun _ => false) a,attempt,checks,List.length_map]

theorem remainder (v : Atom m → Bool) (l : j≤h) (e : proposals q j=a++w::z) :
    ∃c,stages q v (h+1)=lead q v j a w++c := by
  obtain ⟨u,r⟩ := spare q v (Nat.succ_le_succ l)
  refine ⟨record (trial q w).out::(scan q v z++release::u),?_⟩
  rw [r,stages,stage,work,e,lead]
  simp only [scan,List.flatMap_append,List.flatMap_cons,block,List.cons_append,List.nil_append,
    List.append_assoc]

theorem observed (p : Table m) (s : State m) (l : j≤h) (e : proposals s.pc j=a++w::z) :
    seen (run (board p s h) (visit s.pc j a w)) ↔ w=history p s (j+1) := by
  obtain ⟨u,g⟩ := remainder (readout p s) l e
  have r := loaded p s h
  rw [program,g] at r
  have c := Packet.cells r.split
  rw [orbit,length] at c
  rw [seen,c.1,c.2.2]
  exact active p s e

theorem witness (p : Table m) (s : State m) (l : j≤h) :
    ∃a w z,proposals s.pc j=a++w::z ∧ seen (run (board p s h) (visit s.pc j a w)) := by
  obtain ⟨u,z,e⟩ := List.append_of_mem (Reach.Pool.member_history p s (j+1))
  exact ⟨u,_,z,e,(observed p s l e).mpr rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Counter
