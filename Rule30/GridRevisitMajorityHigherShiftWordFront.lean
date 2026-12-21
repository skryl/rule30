import Rule30.GridRevisitMajorityHigherShiftWordRaw
import Rule30.Front

/-!
Reading two diagonally successive cells per tick sees every
rightmost difference in the past cone, with its exact time.
The first difference of two operand words is therefore at a
known site even before the launch and the diagonal encoding.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open Diagonal (Tape)
open Diagonal.Packets (readAt)
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y : Row} {p : Int} {a b : Bool} {u w v : List Bool} {f g : Tape} {r j t : Nat}

private theorem front (east : ∀i>p,x i=y i)
    (prior : ∀k<j,readAt x p k=readAt y p k)
    (last : (readAt x p j).2=(readAt y p j).2)
    (diff : (readAt x p j).1≠(readAt y p j).1) :
    Rightmost x y (p-2*↑j-1) := by
  obtain ⟨i,h⟩ := exists_rightmost (fun e=>diff (by rw [e])) east
  have l : i≤p := by apply Classical.byContradiction;intro q;exact h.1 (east _ (by omega))
  have c : p-2*↑j-1≤i := by
    apply Classical.byContradiction;intro z
    exact diff ((h.after j).2 _ (by omega))
  have z : i=p-2*↑j-1 := by
    apply Classical.byContradiction;intro q
    let k := (p-i).toNat/2
    have m : k≤j := by unfold k;omega
    have d := h.after k
    by_cases e : k=j
    · rw [e] at d
      exact d.1 (by rw [show i+↑j=p-↑j by unfold k at e;omega];exact last)
    have z := prior k (by omega)
    have e : i+↑k=p-↑k ∨ i+↑k=p-↑k-1 := by unfold k;omega
    rcases e with e|e
    · exact d.1 (by rw [e];exact congrArg Prod.snd z)
    · exact d.1 (by rw [e];exact congrArg Prod.fst z)
  rw [←z]
  exact h

private theorem shared (u : List Bool) (w v : List Bool) (f g : Tape)
    (l : j<age u) : stream (u++w) f j=stream (u++v) g j := by
  induction u generalizing j with
  | nil => unfold age at l;simp at l
  | cons a u ih =>
    rw [List.cons_append,List.cons_append]
    match j with
    | 0 => rfl
    | 1 => rfl
    | j+2 =>
      rw [stream,stream]
      exact ih (by unfold age at *;rw [List.length_cons] at l;omega)

private theorem item (u : List Bool) (a : Bool) (w : List Bool) (f : Tape) :
    stream (u++a::w) f (age u)=(!a,true) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [List.cons_append,show age (c::u)=age u+2 by unfold age;rw [List.length_cons];omega,
      stream,ih]

private theorem shaft (h : Route x p b r w f) :
    readAt (run x 1) (p-2)=series (span r) (stream w f) := by
  rw [show p-2=p-1-1 by omega]
  exact h.motion.incoming

theorem initial (h : Route (run x t) p b r (u++false::w) f)
    (d : Route (run y t) p b r (u++true::v) g)
    (e : ∀i>p-3-↑t,x i=y i) :
    Rightmost x y (p-3-↑t-↑(ray r u)) := by
  have a := shaft h
  have c := shaft d
  rw [←run_add] at a c
  have east (i : Int) (l : p-2<i) : run x (t+1) i=run y (t+1) i :=
    light_cone (fun k q _=>e _ (by omega))
  have prior (k : Nat) (l : k<pairs r u) :
      readAt (run x (t+1)) (p-2) k=readAt (run y (t+1)) (p-2) k := by
    rw [a,c,series,series]
    split
    · rfl
    exact shared _ _ _ _ _ (by unfold pairs at l;omega)
  have atPair (q : Bool) (z : List Bool) (f : Tape) :
      series (span r) (stream (u++q::z) f) (pairs r u)=(!q,true) := by
    rw [series,pairs,if_neg (by omega),Nat.add_sub_cancel_left,item]
  have z := front east prior (by rw [a,c,atPair,atPair]) (by rw [a,c,atPair,atPair];decide)
  obtain ⟨i,l⟩ := exists_rightmost (fun e=>z.1 (by rw [e])) e
  have q := z.unique (l.after (t+1))
  rw [show p-3-↑t-↑(ray r u)=i by unfold ray;omega]
  exact l

theorem contactBound (east : ∀i>p-1-↑t,x i=y i)
    (side : run x t (p-1)=run y t (p-1)) (lead : run x t (p-2)=run y t (p-2)) :
    ∀i>p-3-↑t,x i=y i := by
  intro i l
  apply Classical.byContradiction;intro q
  obtain ⟨k,h⟩ := exists_rightmost (fun e=>q (by rw [e])) east
  have a : i≤k := by apply Classical.byContradiction;intro d;exact q (h.2 _ (by omega))
  have c : k≤p-1-↑t := by apply Classical.byContradiction;intro d;exact h.1 (east _ (by omega))
  have g := h.after t
  rcases (show k+↑t=p-1 ∨ k+↑t=p-2 by omega) with e|e
  · rw [e] at g;exact g.1 side
  · rw [e] at g;exact g.1 lead

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
