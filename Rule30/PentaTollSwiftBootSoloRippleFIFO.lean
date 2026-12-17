import Rule30.PentaTollSwiftBootSoloRipple

/-! An ordered prefix is checked directly against two raw input
bits per digit. The queue deletes the two heads and appends just
the emitted contacts. One complete word resets the carry even
when the most significant digit overflows. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def state (x : Row) (k : Nat) := run x (139074*k)
def replay (move : Row → Row) (write : Row → List Bool) (x : Row) (w : List Bool) : Nat → List Bool
  | 0 => w
  | n+1 => replay move write (move x) (w.drop 2++write x) n
def pending := replay next emit
def Valid (x : Row) (w : List Bool) : Nat → Prop
  | 0 => True
  | k+1 => w.take 2=[x 4,flag x] ∧ Valid (next x) (w.drop 2++emit x) k

theorem first (x : Row) : state x 0=x := rfl

theorem advance (x : Row) (k : Nat) : state x (k+1)=state (next x) k := by
  rw [state,state,next,←run_add,show 139074+139074*k=139074*(k+1) by omega]

theorem emptyQ (x : Row) (w : List Bool) : pending x w 0=w := rfl
theorem stepQ (x : Row) (w : List Bool) (n : Nat) :
    pending x w (n+1)=pending (next x) (w.drop 2++emit x) n := by
  unfold pending
  exact replay.eq_2 next emit x w n
theorem stepV (x : Row) (w : List Bool) (n : Nat) :
    Valid x w (n+1) ↔ w.take 2=[x 4,flag x] ∧ Valid (next x) (w.drop 2++emit x) n := Iff.rfl

theorem compose (x : Row) (w : List Bool) (j k : Nat) :
    state x (j+k)=state (state x j) k ∧
      pending x w (j+k)=pending (state x j) (pending x w j) k ∧
      (Valid x w (j+k) ↔ Valid x w j ∧ Valid (state x j) (pending x w j) k) := by
  induction j generalizing x w with
  | zero =>
    rw [Nat.zero_add,first,emptyQ]
    exact ⟨rfl,rfl,iff_of_eq (by change _ = (True ∧ _);simp)⟩
  | succ j ih =>
    obtain ⟨a,b,c⟩ := ih (next x) (w.drop 2++emit x)
    rw [Nat.succ_add,advance,advance]
    rw [stepQ x w (j+k),stepQ x w j,stepV x w (j+k),stepV x w j,a,b,c,and_assoc]
    exact ⟨rfl,rfl,Iff.rfl⟩

variable {x : Row} {w rest : List Bool}

theorem digit (b : Bool) (ws : List Bool) (k : Nat)
    (v : Valid x (code (b::ws)++rest) (k+1)) :
    x 4=b ∧ flag x=(!ws.isEmpty) ∧ Valid (next x) (code ws++(rest++emit x)) k := by
  simp only [Valid,code,List.cons_append,List.take_succ_cons,List.take_zero,List.cons.injEq,
    List.drop_succ_cons,List.drop_zero,List.append_assoc,and_true] at v
  exact ⟨v.1.1.symm,v.1.2.symm,v.2⟩

theorem block (h : Active x) (e : w≠[]) (v : Valid x (code w++rest) w.length) :
    Active (state x w.length) ∧ state x w.length 5=true ∧
    pending x (code w++rest) w.length=rest++code (add (x 5) w) := by
  induction w generalizing x rest with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨d,f,t⟩ := digit b bs bs.length v
    obtain ⟨u,q,_⟩ := status h
    have m := output h
    rw [d,f] at q m
    rw [List.length_cons,advance]
    rw [stepQ x _ bs.length,code,List.cons_append,List.cons_append,
      List.drop_succ_cons,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    cases bs with
    | nil =>
      rw [List.length_nil,first,emptyQ]
      refine ⟨u,q,?_⟩
      rw [m]
      cases x 5 <;> cases b <;> rfl
    | cons a bs =>
      obtain ⟨s,r,g⟩ := ih u (by simp) t
      refine ⟨s,r,?_⟩
      have w : next x 5=(x 5 && b) := q
      rw [g,w,List.append_assoc,m,add.eq_2 (x 5) b (a::bs),
        code.eq_2 (x 5 ^^ b) (add (x 5 && b) (a::bs))]
      have z : (add (x 5 && b) (a::bs)).isEmpty=false := by rw [add];rfl
      rw [z];rfl

theorem increment (h : Active x) (q : x 5=true) (e : w≠[]) (v : Valid x (code w) w.length) :
    Active (state x w.length) ∧ state x w.length 5=true ∧
      pending x (code w) w.length=code (add true w) ∧ value (add true w)=value w+1 := by
  have g := block (rest:=[]) h e (by simpa using v)
  rw [List.append_nil,List.nil_append,q] at g
  exact ⟨g.1,g.2.1,g.2.2,correct _ _⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
