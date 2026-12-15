import Rule30.TwoSixValveScoutRead

/-!
Arithmetic requests sample the physical header first, then wait
for all six target addresses before listening. A decoded letter
is latched during that wait.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)
open Pipe (Port)

def Put (s : Board) (mode : Mode) (x y z : Nat) (u v : Port) :=
  let q := ALU.route mode x y z
  let start := s.after u.now
  Move s u (q.lo.time start) (q.result start) v

def next (s : Board) (u : Port) (z : Line) (o j k : Nat) :=
  if k=0 then 0 else letter s u z o (j+1)

inductive Flow (s : Board) (o : Nat) (mode : Mode) :
    Port → Nat → Nat → Nat → Port → Prop where
  | last {x j : Nat} {u v : Port} : Put s mode x 0 0 u v → Flow s o mode u x j 0 v
  | more {x j k : Nat} {u v f : Port} {z : Line} :
      Listen s u z →
      Put s mode x (letter s u z o j) (next s u z o j k) u v →
      Flow s o mode v (letter s u z o j) (j+1) k f →
      Flow s o mode u x j (k+1) f

variable {s : Board} {o x y a j k : Nat} {mode : Mode} {u v f : Port}
variable {z : Line} {w xs tail : List Nat}

theorem Put.unique (h : Calibrated s) (p : Put s mode x y a u v) (q : Put s mode x y a u f) :
    v=f := Move.unique h p q

theorem Flow.unique (h : Calibrated s) (p : Flow s o mode u x j k v)
    (q : Flow s o mode u x j k f) : v=f := by
  induction p with
  | last g => cases q with | last e => exact Put.unique h g e
  | more r g _ ih =>
    cases q with
    | more p e t =>
      rw [←r.unique p] at e t
      rw [←Put.unique h g e] at t
      exact ih t

theorem Ready.put (h : Ready s o w u) (r : Head s) (mode : Mode) (p : x<6) (q : y<6) (e : a<6) :
    ∃ v, Put s mode x y a u v ∧ Ready s o (w++[gate mode x y a]) v := by
  have l : gate mode x y a<7 := Nat.lt_trans (bounded mode p q) (by decide)
  obtain ⟨b,t,g⟩ := h.write l ((ALU.route mode x y a).lo.time (s.after u.now))
  refine ⟨b,?_,g⟩
  simp only [Put,ALU.computed (h.good.after u.now) (r.after h.good u.now) mode p q e]
  exact t

theorem Ready.inputs (h : Ready s o (w++(y::xs)++tail) u) (t : Listen s u z) :
    Scout.letter s u z o w.length=y ∧ next s u z o w.length xs.length=data xs 0 := by
  constructor
  · rw [h.value t (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_refl _)]
    simp
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [next,if_neg (by simp),h.value t (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp [data,Nat.add_sub_cancel_left]

theorem Ready.flow (h : Ready s o (w++xs++tail) u) (r : Head s) (mode : Mode)
    (l : Allowed xs) (p : x<6) :
    ∃ v, Flow s o mode u x w.length xs.length v ∧
      Ready s o (w++xs++tail++sweep mode x xs) v := by
  induction xs generalizing w tail x u with
  | nil =>
    obtain ⟨v,g,t⟩ := h.put r mode p (by decide : 0<6) (by decide : 0<6)
    exact ⟨v,.last g,t⟩
  | cons y xs ih =>
    have q : y<6 := l 0
    have e : data xs 0<6 := l 1
    obtain ⟨v,g,t⟩ := h.put r mode p q e
    obtain ⟨z,f⟩ := h.earlier
    have a : Listen s u z := f
    obtain ⟨u',v'⟩ := h.inputs a
    have k : Ready s o ((w++[y])++xs++(tail++[gate mode x y (data xs 0)])) v := by
      simpa only [List.append_assoc,List.singleton_append] using t
    obtain ⟨b,x',y'⟩ := ih k (fun j => l (j+1)) q
    rw [List.length_append,List.length_singleton] at x'
    refine ⟨b,Flow.more (v:=v) a ?_ ?_,?_⟩
    · rw [u',v'];exact g
    · rw [u'];exact x'
    simpa only [List.append_assoc,List.singleton_append,sweep] using y'

end Rule30.Two.Six.Valve.Scout
