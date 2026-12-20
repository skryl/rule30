import Rule30.HiddenFollowWanderQuery

/-!
The count is steered by the register itself. At every split of a
record's program the cell at the computed position is the running
state. Replacing that one bit replaces the entire remaining count
by the count starting from the written value. The contribution
already made by the visited prefix is retained.
-/
namespace Rule30.HiddenFollow.Phase.Wander.Count
open HiddenTile.Relay (put)
open Pair (Bits Initial)
open Ruler (frame)

variable {m k n : Nat} {f g : Bits} {u v : List Bool} {x : Row} {d : Bool}

def reg (d : Bool) : List Bool → Bool
  | [] => d
  | a::v => reg (d ^^ a) v

theorem end_bit (d : Bool) (u : List Bool) : value d (runBits u)=reg d u := by
  induction u generalizing d with
  | nil => rfl
  | cons a u ih => rw [runBits,(algebra _ _ _).2.2.1,(cell _ _).2.2.1,ih,reg]

theorem plus (d : Bool) (u v : List Bool) :
    runBits (u++v)=runBits u++runBits v ∧ count d (u++v)=count d u+count (reg d u) v := by
  induction u generalizing d with
  | nil => simp [runBits,reg,count]
  | cons a u ih =>
    obtain ⟨e,t⟩ := ih (d ^^ a)
    rw [List.cons_append,runBits,runBits,count,count,reg,e,t,List.append_assoc,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

def pre (u : List Bool) := 366685*u.length+2482*count true u
def site (m : Nat) (u : List Bool) : Int :=
  control m-490785*↑u.length+↑(pre u)
def column (u v : List Bool) (e : Bool) := count true u+count e v
def remaining (u v : List Bool) (e : Bool) :=
  366685*v.length+2482*count e v+7484*column u v e+7484

def rest (b : Record m) (v : List Bool) :=
  runBits v++(.op .one::(bank b.cells++b.back))

theorem valid (b : Record m) (h : b.bits=u++v) (e : Bool) :
    column u v e<b.cells.length := by
  have q := b.rows
  rw [h,List.length_append] at q
  have := complementary true u
  have := complementary e v
  rw [column,b.columns]
  omega

theorem ready (b : Record m) (e : b.bits=u++v)
    (h : Live x (control m-519) true b.code) :
    Live (run x (pre u)) (site m u-519) (reg true u) (rest b v) := by
  have q : b.code=runBits u++rest b v := by
    rw [Record.code,Record.front,e,(plus true u v).1,rest,List.append_assoc,List.append_assoc]
    simp
  rw [q] at h
  have z := (h.go (u:=runBits u)).physical
  rw [end_bit,(path u true).1,(path u true).2.2,
    show control m-519-↑(490785*u.length:Nat)+↑(366685*u.length+2482*count true u:Nat)=
      site m u-519 by unfold site pre;omega] at z
  exact z

theorem continue_read (b : Record m) (e : b.bits=u++v)
    (h : Live x (site m u-519) d (rest b v)) :
    let t := remaining u v d
    let z := b.cells[column u v d]'(valid b e d)
    run x t (-1913)=z ∧ run x (t+3742) (-3154)=z := by
  obtain ⟨a,w,s,g,t,r⟩ := locate b.cells true _ (valid b e d)
  have q : rest b v=(runBits v++Cmd.op .one::a)++Cmd.op .hold::(w++b.back) := by
    rw [rest,s]
    simp
  rw [q] at h
  have z := h.go (u:=runBits v++Cmd.op .one::a)
  obtain ⟨y,_,l,j,_⟩ := algebra d (runBits v) (Cmd.op .one::a)
  rw [y,l,j,(path v d).1,(path v d).2.2,space,time,value,Cmd.space,Cmd.ticks,
    show (Cmd.op .one).apply (value d (runBits v))=true by rfl,g,t,r] at z
  have m1 := b.rows
  rw [e,List.length_append] at m1
  have p := z.1.raw
  have p1 := z.next.1.raw
  rw [frame] at p
  rw [←Ruler.add,frame,Cmd.space,Cmd.ticks,Cmd.apply,Unary.Op.apply] at p1
  unfold site control pre at p p1
  dsimp only [remaining]
  have same {t u : Nat} {i j : Int} {z : Bool} (r : run x t i=z) (l : t=u) (q : i=j) :
      run x u j=z := by rwa [l,q] at r
  exact ⟨same p (by omega) (by unfold column;omega),same p1 (by omega) (by unfold column;omega)⟩

theorem address (b : Rows m) (l : k<n) (h : Initial f g k) (e : (b k).bits=u++v) :
    let y := run (row b n f g) (start m k+pre u)
    let i := site m u
    y i=reg true u ∧
      ∀d,run (put y i d) (remaining u v d) (-1913)=
        (b k).cells[column u v d]'(valid _ e d) := by
  have z := ready _ e (current b h l)
  have r := z.1.raw
  rw [show site m u-519+519=site m u by omega] at r
  dsimp only
  rw [run_add]
  refine ⟨r,fun d => ?_⟩
  have q := z.write d
  rw [show site m u-519+519=site m u by omega] at q
  exact (continue_read _ e q).1

end Rule30.HiddenFollow.Phase.Wander.Count
