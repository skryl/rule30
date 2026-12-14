import Rule30.WatchHeadBoundary

/-!
An arbitrary control word, target and enable are literal inputs to one
Rule 30 gate. The gate restores a specified unrelated word immediately
to its left while writing the target. All sites outside the specified
interval are free.
-/
namespace Rule30.HeadBoundary

/-- Index each cell by its initial site plus one site per tick. -/
def rays (x : Row) (t : Nat) : Row := fun i => run x t (i+↑t)

theorem rays_zero (x : Row) : rays x 0=x := by
  funext i
  simp [rays,run]

theorem rays_add (x : Row) (t s : Nat) : rays x (t+s)=rays (rays x t) s := by
  have g (r : Nat) (i : Int) : run (rays x t) r i=run x (t+r) (i+↑t) := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      rw [run,step,Nat.add_succ,run,step,ih,ih,ih,show i-1+↑t=i+↑t-1 by omega,
        show i+1+↑t=i+↑t+1 by omega]
  funext i
  rw [rays,rays,g,show i+↑s+↑t=i+↑(t+s:Nat) by omega]

def Holds (x : Row) (w : List Bool) := ∀ i : Nat, ∀ h : i<w.length, x ↑i=w[i]

variable {x : Row} {u v : List Bool} {n : Nat}

theorem Holds.take (h : Holds x (u++v)) : Holds x u := by
  intro i hi
  rw [h i (by simp;omega),List.getElem_append_left hi]

theorem Holds.after (h : Holds x (u++v)) (i : Nat) (hi : i<v.length) :
    x (↑u.length+↑i)=v[i] := by
  rw [←Int.natCast_add,h _ (by simp;omega),List.getElem_append_right (by omega)]
  congr 1;omega

theorem Holds.top {b : Bool} (h : Holds x (u++[b])) : x ↑u.length=b := by
  simpa using h.after 0 (by simp)

theorem Holds.attach {b : Bool} (h : Holds x u) (g : x ↑u.length=b) :
    Holds x (u++[b]) := by
  intro i hi
  simp at hi
  by_cases p : i<u.length
  · rw [List.getElem_append_left p,h]
  have q : i=u.length := by omega
  subst i
  rw [List.getElem_append_right (by omega)]
  simpa using g

theorem blank_iff (x : Row) (j : Int) (w : List Bool)
    (seen : ∀ (i : Nat) (h : i<w.length), x (j+2+↑i)=w[i])
    (guard : x (j+1)=false) (tail : ∀ i, j+2+↑w.length≤i → x i=false) :
    (∀ i, j<i → x i=false) ↔ w.any id=false := by
  rw [List.any_eq_false]
  constructor
  · intro g a h
    obtain ⟨i,e,rfl⟩ := List.getElem_of_mem h
    simpa using (seen i e).symm.trans (g _ (by omega))
  intro g i hi
  by_cases l : j+2+↑w.length≤i
  · exact tail i l
  by_cases e : i=j+1
  · rw [e,guard]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=j+2+↑k := ⟨(i-(j+2)).toNat,by omega⟩
  have r : k<w.length := by omega
  rw [seen _ r]
  simpa using g w[k] (List.getElem_mem r)

structure Gate where
  target : Bool
  field : List Bool
  deriving Repr, DecidableEq

namespace Gate

def eval (g : Gate) (d : Bool) := g.target ^^ (d && !g.field.any id)
def body (g : Gate) (u : List Bool) := u++(g.target::false::g.field)
def wait (g : Gate) (u : List Bool) := power (g.body u).length
def bound (g : Gate) (u : List Bool) := u.length+2*g.wait u
def pad (g : Gate) (u : List Bool) :=
  g.body u ++ List.replicate (g.bound u-(g.body u).length) false

theorem room (g : Gate) (u : List Bool) :
    (g.body u).length<g.bound u := by
  have e : (g.body u).length<2*g.wait u := capacity _
  unfold bound
  omega

theorem length (g : Gate) (u : List Bool) : (g.pad u).length=g.bound u := by
  have := g.room u
  simp [pad]
  omega

theorem grow (g : Gate) (u : List Bool) : u.length<(g.pad u).length := by
  have := g.room u
  simp [body] at this
  rw [length]
  omega

variable {g : Gate} {d : Bool}

private def ref (x : Row) (g : Gate) (u : List Bool) : Row :=
  fun i => if i<↑(g.body u).length then x i else false

private theorem support (x : Row) (g : Gate) (u : List Bool) :
    ∀ i, ↑(g.body u).length≤i → ref x g u i=false :=
  fun i hi => if_neg (by omega)

private theorem returns_to (x : Row) (g : Gate) (u : List Bool) :
    ∀ i, 0≤i → rays (ref x g u) (g.wait u) i=ref x g u i := by
  intro i hi
  have f := returns (j:=0) (x:=ref x g u) (g.body u).length
    (fun j p => support x g u _ (by omega)) 0 i hi
  simpa [rays,wait,run] using f

private theorem same_before (h : Holds x (g.pad u)) :
    ∀ i, 0≤i → i<↑(g.bound u) → ref x g u i=x i := by
  intro i hi e
  rw [ref]
  split
  · rfl
  rename_i l
  let k := (i-↑(g.body u).length).toNat
  have p : k<(List.replicate (g.bound u-(g.body u).length) false).length := by
    rw [List.length_replicate];unfold k;omega
  have z := Holds.after (u:=g.body u) (v:=List.replicate
    (g.bound u-(g.body u).length) false) h k p
  rw [show ↑(g.body u).length+↑k=i by unfold k;omega,List.getElem_replicate] at z
  exact z.symm

/-- Each unread bit is present on its original ray at the write tick. -/
theorem kept (h : Holds x (g.pad u)) : Holds (rays x (g.wait u)) u := by
  intro i hi
  have e : ↑(g.bound u)=↑u.length+2*(↑(g.wait u):Int) := by simp [bound]
  have a : Holds x (g.body u) := h.take
  have b : Holds x u := Holds.take (v:=g.target::false::g.field) a
  have f : rays (ref x g u) (g.wait u) ↑i=rays x (g.wait u) ↑i :=
    light_cone (fun j p q => same_before h _ (by omega) (by omega))
  rw [←f,returns_to _ _ _ _ (by omega),same_before h _ (by omega) (by omega),b _ hi]

theorem result (h : Holds x (g.pad u++[d])) :
    rays x (g.wait u) ↑u.length=g.eval d := by
  let r := ref x g u
  let j : Int := ↑u.length
  have l : ↑(g.body u).length=j+2+(↑g.field.length:Int) := by simp [j,body];omega
  have e : ↑(g.bound u)=j+2*(↑(g.wait u):Int) := by simp [j,bound]
  have len := g.room u
  have pos : 0<g.wait u := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have s := same_before h.take
  have left : Holds x (u++(g.target::false::g.field)) := h.take.take
  have right : ∀ (i : Nat) (hi : i<(g.target::false::g.field).length),
      r (j+↑i)=(g.target::false::g.field)[i] := by
    intro i hi
    simp only [List.length_cons] at hi
    exact (s _ (by unfold j;omega) (by omega)).trans (left.after _ hi)
  have a : r j=g.target := by simpa using right 0 (by simp)
  have z : r (j+1)=false := by simpa using right 1 (by simp)
  have w : ∀ (i : Nat) (hi : i<g.field.length),r (j+2+↑i)=g.field[i] := by
    intro i hi
    have k := right (i+2) (by simp;omega)
    rw [show j+↑(i+2:Nat)=j+2+↑i by omega] at k
    exact k
  have empty := blank_iff r j g.field w z (fun i hi => support _ _ _ _ (by omega))
  have v : x (j+2*↑(g.wait u))=d := by
    rw [←e,←length]
    exact h.top
  have q := toggle (x:=r) (y:=x) (j:=j) pos
    (fun i hi h' => s _ (by unfold j at *;omega) (by omega))
    (fun i hi => support _ _ _ _ (by omega))
    (fun i hi => returns_to _ _ _ i (by unfold j at *;omega)) z
  rw [a,v,empty] at q
  change rays x (g.wait u) j ≠ g.target ↔ _ at q
  change rays x (g.wait u) j=_
  unfold eval
  revert q
  cases rays x (g.wait u) j <;> cases g.target <;> cases d <;>
    cases g.field.any id <;> decide

theorem written (h : Holds x (g.pad u++[d])) :
    Holds (rays x (g.wait u)) (u++[g.eval d]) :=
  (kept h.take).attach (result h)

end Gate
end Rule30.HeadBoundary
