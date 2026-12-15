import Rule30.CompassQueueFlareFocusBatch

/-! Every preceding Queue move uses the same physical clock.
The durations for the first pass fit together without resets. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Fast (Clock)
open Pulse (Word)
open CTS (Program Config initial next)

variable (p : Program)

theorem batchAppend (j : Nat) (u v : Word) :
    batch p j (u++v)=batch p j u++batch p (j+address u) v := by
  induction u generalizing j with
  | nil => simp [batch,address]
  | cons b u ih =>
    rw [List.cons_append,batch,batch,ih,List.append_assoc,
      show j+3+address u=j+address (b::u) by simp [address];omega]

theorem costed (u : Word) (b : Bool) (w : Word) :
    duration p u (w.length+1)+cost p (address u) b (w++batch p 0 u)=
      duration p (u++[b]) w.length := by
  apply Nat.add_left_cancel (n:=launch 0 ((u++[b])++w))
  rw [stamp p (u++[b]) w,←Nat.add_assoc,List.append_assoc,
    show [b]++w=b::w from rfl,←List.length_cons (a:=b) (as:=w),stamp,List.cons_append,crossed p _ _ _ |>.2,
    batchAppend,Nat.zero_add,batch,batch,List.append_nil,List.append_assoc,
    show address (u++[b])=address u+3 by simp [address];omega]

theorem earlier (u v : Word) (l : Nat) :
    duration p u (v.length+l)≤duration p (u++v) l := by
  induction v generalizing u with
  | nil => simp
  | cons b v ih =>
    let w := List.replicate (v.length+l) false
    have e : duration p u (w.length+1)≤duration p (u++[b]) w.length := by
      rw [←costed]
      omega
    rw [show w.length=v.length+l by simp [w]] at e
    rw [List.length_cons,show v.length+1+l=v.length+l+1 by omega,
      show u++b::v=(u++[b])++v by simp]
    exact Nat.le_trans e (ih _)

theorem strictly (u v : Word) (b : Bool) (l : Nat) :
    duration p u ((b::v).length+l)<duration p (u++b::v) l := by
  let w := List.replicate (v.length+l) false
  have e : duration p u (w.length+1)<duration p (u++[b]) w.length := by
    rw [←costed]
    exact Nat.lt_add_of_pos_right (crossed ..).1
  rw [show w.length=v.length+l by simp [w]] at e
  rw [List.length_cons,show v.length+1+l=v.length+l+1 by omega,
    show u++b::v=(u++[b])++v by simp]
  exact Nat.lt_of_lt_of_le e (earlier p _ _ _)

variable {p : Program} {c : Clock} {u w : Word} {b : Bool}

theorem command (g : c.Loaded p) (e : c.E=launch 0 (u++b::w)) :
    let n := duration p u (w.length+1)
    let s := iterateSource next (initial p (u++b::w)) u.length
    c.State s n ∧ c.parse (c.row n) (address u) s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,c.RawMove (Fast.shape p) (c.row n) d ↔ d=t) ∧
      n+t=duration p (u++[b]) w.length ∧ c.State (next s) (n+t) := by
  let n := duration p u (w.length+1)
  have a := state p e
  have z : c.E+n=launch (address u) (b::(w++batch p 0 u)) := by
    rw [e]
    exact stamp p u (b::w)
  have m := c.rawMove g z
  have v := (c.rawTransition g a).2 _ ((m _).mpr rfl)
  dsimp only
  refine ⟨a,?_,_,v.1,m,costed ..,v.2⟩
  rw [complete]
  exact (c.parsed z ..).mpr ⟨rfl,rfl⟩

theorem allPrior (g : c.Loaded p) (e : c.E=launch 0 (u++w)) (i : Nat) (l : i<u.length) :
    let s := iterateSource next (initial p (u++w)) i
    ∃ n<duration p u w.length,c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ n+t≤duration p u w.length ∧
        (∀ d,c.RawMove (Fast.shape p) (c.row n) d ↔ d=t) ∧ c.State (next s) (n+t) := by
  have v : ∃ a b r,u=a++(b::r) ∧ i=a.length := by
    have f := List.take_append_drop i u
    cases z : u.drop i with
    | nil => have := List.length_drop (i:=i) (l:=u);rw [z,List.length_nil] at this;omega
    | cons b r =>
      rw [z] at f
      exact ⟨u.take i,b,r,f.symm,by rw [List.length_take,Nat.min_eq_left (by omega)]⟩
  obtain ⟨a,b,r,rfl,rfl⟩ := v
  rw [List.append_assoc,List.cons_append] at e ⊢
  obtain ⟨s,d,t,h,m,z,y⟩ := command g e
  have k := earlier p (a++[b]) r w.length
  rw [List.append_assoc,show [b]++r=b::r from rfl,←List.length_append] at k
  exact ⟨_,by omega,s,d,t,h,Nat.le_trans (Nat.le_of_eq z) k,m,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
