import Rule30.RecurrentCoupleRun

/-!
Both copies of the two-bit write are legal starting rows in
right-moving coordinates. Each permits all four independent
settings of the two cells. The output passes into a fresh copy.
-/
namespace Rule30.Recurrent.Couple

def stage (w : Bool) : Nat := if w then 7 else 3
def slot (w : Bool) : Int := if w then 63 else 69
def readout (w : Bool) : Int := if w then 11 else 16

def view (x : Row) (e h : Pair) (w : Bool) : Row :=
  if w then fun i => copy x e h (i+7)
  else fun i => first x e (i+3)

def Live (y : Row) (w : Bool) : Prop :=
  ∃ x g e h, Ready x (label g) ∧ y = view x e h w

def stored (y : Row) (w : Bool) := pair y (slot w)
def sentRow (y : Row) (w r : Bool) := Dual.mark (Ruler.frame y (24-stage w)) 38 r

def advanceContact (y : Row) (w r : Bool) (d : Nat) : Row :=
  fun i => Ruler.frame (sentRow y w r) (13*d-24+stage (!w)) (i-19*(d:Int))

theorem bit_twice (x : Row) (j : Int) (e f : Bool) :
    Dual.mark (Dual.mark x j e) j f = Dual.mark x j (e ^^ f) := by
  funext i
  by_cases q : i=j <;> cases e <;> cases f <;> simp [Dual.mark,toggle,q]

theorem distinct_bits (x : Row) (j k : Int) (e f : Bool) (ne : j ≠ k) :
    Dual.mark (Dual.mark x j e) k f = Dual.mark (Dual.mark x k f) j e := by
  funext i
  by_cases q : i=j
  · cases e <;> cases f <;> simp [Dual.mark,toggle,q,ne]
  · cases e <;> cases f <;> simp [Dual.mark,toggle,q]

theorem twice (x : Row) (j : Int) (e f : Pair) :
    mark (mark x j e) j f = mark x j (both e f) := by
  unfold mark
  rw [distinct_bits _ (j+1) j _ _ (by omega),bit_twice,bit_twice]
  rfl

theorem move (x : Row) (k j : Int) (e : Pair) :
    mark (fun i => x (i+k)) j e = fun i => mark x (j+k) e (i+k) := by
  funext i
  obtain ⟨u,v⟩ := e
  cases u <;> cases v <;> simp [mark,Dual.mark,toggle,show j+k+1=j+1+k by omega]

variable {x y : Row} {g w : Bool}

theorem Live.marked (a : Live y w) (f : Pair) : Live (mark y (slot w) f) w := by
  obtain ⟨x,g,e,h,u,rfl⟩ := a
  cases w
  · refine ⟨x,g,both e f,h,u,?_⟩
    change mark (fun i => first x e (i+3)) 69 f = _
    rw [move]
    change (fun i => mark (first x e) 72 f (i+3)) = _
    simp only [first,twice]
    rfl
  · refine ⟨x,g,e,both h f,u,?_⟩
    change mark (fun i => copy x e h (i+7)) 63 f = _
    rw [move]
    change (fun i => mark (copy x e h) 70 f (i+7)) = _
    simp only [copy,twice]
    rfl

theorem positions (x : Row) (e h : Pair) (w : Bool) :
    stored (view x e h w) w = if w then pair (copy x e h) 70 else pair (first x e) 72 := by
  cases w <;> rfl

theorem ordinary_view (x : Row) (w : Bool) :
    view x quiet quiet w = Ruler.frame x (stage w) := by
  cases w
  · rfl
  · funext j
    change copy x quiet quiet (j+7) = _
    rw [quiet_copy]; rfl

theorem ordinary_stored (a : Ready x (label g)) (w : Bool) :
    stored (view x quiet quiet w) w = source g := by
  rw [positions,copied_pair a,written a]
  simp [both,quiet]

theorem view_as (a : Live y w) :
    ∃ x g e h, Ready x (label g) ∧ pair (copy x e h) 70 = stored y w ∧
      ∀ r, sentRow y w r = fun j => emit x e h r (j+24) := by
  obtain ⟨x,g,e,h,u,rfl⟩ := a
  cases w
  · refine ⟨x,g,e,quiet,u,?_,?_⟩
    · rw [copied_pair u,positions];simp [both,quiet]
    · intro r
      funext j
      have a : Ruler.frame (view x e h false) (24-stage false) j =
          run (copy x e quiet) 17 (j+24) := by
        change run (fun i => first x e (i-(-3))) 21 (j+21) =
          run (run (first x e) 4) 17 (j+24)
        rw [translate,← run_add]
        congr 1
        omega
      cases r <;> simp [sentRow,emit,Dual.mark,toggle,a,show j+24=62 ↔ j=38 by omega]
  · refine ⟨x,g,e,h,u,by rfl,?_⟩
    intro r
    funext j
    have a : Ruler.frame (view x e h true) (24-stage true) j =
        run (copy x e h) 17 (j+24) := by
      change run (fun i => copy x e h (i-(-7))) 17 (j+17) = _
      rw [translate]
      congr 1
      omega
    cases r <;> simp [sentRow,emit,Dual.mark,toggle,a,show j+24=62 ↔ j=38 by omega]

theorem Live.read (a : Live y w) (r : Bool) :
    sentRow y w r 38 = (law (stored y w) ^^ r) := by
  obtain ⟨x,g,e,h,u,b,v⟩ := view_as a
  rw [v,← b]
  exact answer u e h r

theorem Live.invert (a : Live y w) (r : Bool) :
    Ruler.frame (sentRow y w r) (37-(24-stage w)) (readout w) =
      !(sentRow y w r 38) := by
  obtain ⟨x,g,e,h,u,_,v⟩ := view_as a
  rw [v]
  change Ruler.frame (fun i => emit x e h r (i-(-24))) _ _ = _
  rw [Ruler.frame,translate]
  cases w
  · exact (inverted u e h r).1
  · exact (inverted u e h r).2

theorem Live.alarm (a : Live y w) :
    Ruler.frame y 37 (readout w) = !(law (stored y w)) := by
  have v := a.invert false
  rw [a.read,Bool.xor_false] at v
  change Ruler.frame (Ruler.frame y (24-stage w)) _ _ = _ at v
  rwa [← Ruler.add,show 24-stage w+(37-(24-stage w))=37 by omega] at v

end Rule30.Recurrent.Couple
