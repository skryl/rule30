import Rule30.TwoSixValveDualALU

/-!
Write the measured bits into the standard aligned six-tap window.
A missing neighbor is physical symbol 4, the encoding of zero.
The operand stream is never decoded by this machine.
-/
namespace Rule30.Two.Six.Valve.Dual
open Ray.Field (Board)
open Track (Port Line Listen Ready Write letter)

def Put (s : Board) (mode : Mode) (a b c : Nat) (u v : Port) :=
  let q := sample (s.after u.now) mode a b c
  Write s u q.lag q.value v

def next (s : Board) (u : Port) (z : Line) (o j k : Nat) :=
  if k=0 then symbol 0 else letter s u z o (j+1)

inductive Flow (s : Board) (o : Nat) (mode : Mode) :
    Port → Nat → Nat → Nat → Port → Prop where
  | last {x j : Nat} {u v : Port} :
      Put s mode x (symbol 0) (symbol 0) u v → Flow s o mode u x j 0 v
  | more {x j k : Nat} {u v f : Port} {z : Line} :
      Listen s u z →
      Put s mode x (letter s u z o j) (next s u z o j k) u v →
      Flow s o mode v (letter s u z o j) (j+1) k f →
      Flow s o mode u x j (k+1) f

variable {s : Board} {o x y a j k : Nat} {mode : Mode} {u v f : Port}
variable {z : Line} {w xs tail : List Nat}

theorem Flow.unique (p : Flow s o mode u x j k v)
    (q : Flow s o mode u x j k f) : v=f := by
  induction p with
  | last g => cases q with | last e => exact Write.unique g e
  | more r g _ ih =>
    cases q with
    | more p e t =>
      rw [←r.unique p] at e t
      rw [←Write.unique g e] at t
      exact ih t

theorem put (h : Ready s o w u) (r : Head s) (mode : Mode)
    (p : x<6) (q : y<6) (e : a<6) :
    ∃ v, Put s mode (symbol x) (symbol y) (symbol a) u v ∧
      Ready s o (w++[symbol (gate mode x y a)]) v := by
  have l : symbol (gate mode x y a)<7 := Nat.lt_trans (legal (bounded mode p q)) (by decide : 6<7)
  let z := sample (s.after u.now) mode (symbol x) (symbol y) (symbol a)
  obtain ⟨b,t,g⟩ := h.write l z.lag
  refine ⟨b,?_,g⟩
  have c := computed (h.valid.1.after u.now) (r.after h.valid.1 u.now) mode p q e
  simp only [Put,c.1]
  exact t

theorem inputs (h : Ready s o (w++(symbol y::xs.map symbol)++tail) u)
    (t : Listen s u z) :
    letter s u z o w.length=symbol y ∧
    next s u z o w.length xs.length=symbol (data xs 0) := by
  obtain ⟨p,q⟩ := h.inputs t
  refine ⟨p,?_⟩
  cases xs with
  | nil => rfl
  | cons a xs =>
    simp only [Track.next,next,List.map_cons,List.length_cons,Nat.succ_ne_zero,if_false] at q ⊢
    exact q

theorem flow (h : Ready s o (w++xs.map symbol++tail) u) (r : Head s) (mode : Mode)
    (l : Allowed xs) (p : x<6) :
    ∃ v, Flow s o mode u (symbol x) w.length xs.length v ∧
      Ready s o (w++xs.map symbol++tail++(sweep mode x xs).map symbol) v := by
  induction xs generalizing w tail x u with
  | nil =>
    obtain ⟨v,g,t⟩ := put h r mode p (by decide : 0<6) (by decide : 0<6)
    exact ⟨v,.last g,t⟩
  | cons y xs ih =>
    have q : y<6 := l 0
    have e : data xs 0<6 := l 1
    obtain ⟨v,g,t⟩ := put h r mode p q e
    obtain ⟨z,a⟩ := h.known
    have f : Listen s u z := a
    have b : Ready s o (w++(symbol y::xs.map symbol)++tail) u := h
    obtain ⟨u',v'⟩ := inputs b f
    have m : Ready s o ((w++[symbol y])++xs.map symbol++
        (tail++[symbol (gate mode x y (data xs 0))])) v := by
      simpa only [List.map_cons,List.append_assoc,List.singleton_append] using t
    obtain ⟨d,x',y'⟩ := ih m (fun j => l (j+1)) q
    rw [List.length_append,List.length_singleton] at x'
    refine ⟨d,Flow.more (v:=v) f ?_ ?_,?_⟩
    · rw [u',v'];exact g
    · rw [u'];exact x'
    simpa only [List.append_assoc,List.singleton_append,sweep,List.map_cons] using y'

end Rule30.Two.Six.Valve.Dual
