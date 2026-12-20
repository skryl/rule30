import Rule30.TrackSpoolQuotientFieldForkGate

/-!
A program of decisions on independent data cells. At each visit, the
control input is the preceding answer. Both inputs are bits in the same
ordinary Rule 30 row. Each table selects either of two unary operations
on the new datum, according to the old answer. No later section is
prepared according to a computed answer.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open HiddenTile.Relay (put)

abbrev Program := List (Table × Bool)

def line (j : Int) : Program → Row → Row
  | [], w => w
  | (g,b)::v, w => gate j g b (line (j-drift) v w)

def eval (q : Bool) : Program → Bool
  | [] => q
  | (g,b)::v => eval (g q b) v

def ticks (n : Nat) := period*n
def site (j : Int) (n : Nat) := j-drift*↑n

variable {z w : Row} {j : Int} {q b d : Bool} {g : Table} {u v : Program}

theorem advance (h : Waiting z j q (line j u w)) :
    Waiting (run z (ticks u.length)) (site j u.length) (eval q u) w := by
  induction u generalizing z j q with
  | nil => simpa [ticks,site,eval,line,run] using h
  | cons a v ih =>
    obtain ⟨f,c⟩ := a
    rw [line] at h
    have l := ih (action h).2.2.2
    rw [←run_add] at l
    rw [List.length_cons,ticks,eval,site,Nat.mul_succ,Nat.add_comm,Int.natCast_add,
      Int.natCast_one,Int.mul_add,Int.mul_one,Int.add_comm (drift*↑v.length),←Int.sub_sub]
    exact l

theorem join (j : Int) (u v : Program) (w : Row) :
    line j (u++v) w=line j u (line (site j u.length) v w) := by
  induction u generalizing j with
  | nil => simp [site,line]
  | cons a u ih =>
    obtain ⟨g,b⟩ := a
    rw [List.cons_append,line,line,ih,List.length_cons]
    rw [show site j (u.length+1)=site (j-drift) u.length by unfold site drift;omega]

theorem cut (h : Waiting z j q (line j (u++v) w)) :
    Waiting (run z (ticks u.length)) (site j u.length) (eval q u)
      (line (site j u.length) v w) := by
  rw [join] at h
  exact advance h

theorem trace (h : Waiting z j q (line j (u++(g,b)::v) w)) :
    let k := ticks u.length
    let i := site j u.length
    let a := run z k i
    let x := run z k (i-19)
    a=eval q u ∧ x=b ∧ run z (k+emit) (point i)=g a x ∧
    run z (k+period) (i-drift)=run z (k+emit) (point i) := by
  have f := cut h
  rw [line] at f
  obtain ⟨a,x,y,t⟩ := action f
  dsimp only
  rw [run_add,run_add]
  refine ⟨a,x,y,?_⟩
  rw [y,a,x]
  exact control t.1

theorem fresh (h : Waiting z j q (line j (u++(g,b)::v) w)) (d : Bool) :
    let y := run z (ticks u.length)
    let i := site j u.length
    let r := put y (i-19) d
    (∀k,k≠i-19 → r k=y k) ∧ Waiting r i (eval q u) (line i ((g,d)::v) w) := by
  have f := cut h
  rw [line] at f
  exact ⟨fun _ e => if_neg e,assign (w:=stage _ _ _) (b:=b) f d⟩

theorem steer (h : Waiting z j q (line j (u++(g,b)::v) w)) :
    let y := run z (ticks u.length)
    let i := site j u.length
    let r := trial y i
    (∀k,r k≠run y emit k ↔ k=point i) ∧
      Waiting (run r 15042) (i-drift) (!(g (eval q u) b)) (line (i-drift) v w) := by
  have f := cut h
  rw [line] at f
  exact cause f

end Rule30.TrackSpool.Quotient.Field.Fork
