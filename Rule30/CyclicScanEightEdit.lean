import Rule30.CyclicScanEightRun

/-! At every generated boundary, deleting an arbitrary logical letter can be achieved by erasing just one high in the actual binary word. Two adjacent four-zero gaps are phase-neutral and leave all other coordinates unchanged. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

/-- Remove just one binary high. Both exterior strings remain identical. -/
def Erase (x y : Word) := ∃l r,x=l++true::r ∧ y=l++false::r

theorem Erase.attach {x y : Word} (h : Erase x y) (u v : Word) :
    Erase (u++x++v) (u++y++v) := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨u++l,r++v,by simp [List.append_assoc]⟩

theorem Erase.before {x y : Word} (h : Erase x y) (u : Word) : Erase (u++x) (u++y) := by
  simpa using h.attach u []

theorem Erase.after {x y : Word} (h : Erase x y) (v : Word) : Erase (x++v) (y++v) := by
  simpa using h.attach [] v

def offset (b : Bool) (z : Cell) :=
  (if z.1 then 4 else 0) + (if b then 2 else 0) + (if z.2 then 1 else 0)

theorem localErase (b : Bool) (z : Cell) :
    Erase (record b (some z)) (record b none++record b none) := by
  refine ⟨List.replicate (offset b z) false,List.replicate (7-offset b z) false,?_⟩
  rcases z with ⟨x,y⟩
  cases b <;> cases x <;> cases y <;> decide +kernel

theorem remove (b p : Bool) (u : Script) (x : Tape) (z : Cell) (y : Tape)
    (h : (scan p u).2=x++z::y) :
    ∃v,Erase (tape b u) (tape b v) ∧ scan p v=((scan p u).1,x++y) := by
  induction u generalizing p x with
  | nil =>
    change []=x++z::y at h
    simp at h
  | cons a u ih =>
    cases a with
    | none =>
      obtain ⟨v,e,f⟩ := ih (!p) x h
      exact ⟨none::v,e.before _,f⟩
    | some c =>
      change mask p c::(scan p u).2=x++z::y at h
      cases x with
      | nil =>
        have e : (scan p u).2=y := (List.cons.inj h).2
        refine ⟨none::none::u,?_,?_⟩
        · rw [tape,tape,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,←List.append_assoc]
          exact (localErase b c).after _
        rw [scan,scan,Bool.not_not,scan,List.nil_append]
        dsimp only
        rw [←e]
      | cons a x =>
        rw [List.cons_append] at h
        obtain ⟨rfl,f⟩ := List.cons.inj h
        obtain ⟨v,e,g⟩ := ih p x f
        refine ⟨some c::v,e.before _,?_⟩
        rw [scan,g,scan,List.cons_append]

def One {p : CTS.Program} (c d : CTS.Config p) := c.phase=d.phase ∧ Erase c.tape d.tape

theorem Holds.erase {m : Machine} {b q : Bool} {c : CTS.Config (program m)} {u v : Tape}
    {z : Cell} (h : Holds m c b (q,u++z::v)) :
    ∃d,One c d ∧ Holds m d b (q,u++v) := by
  obtain ⟨p,w,rfl,e⟩ := h
  obtain ⟨w',f,k⟩ := remove b p w u z v (by rw [e])
  rw [e] at k
  exact ⟨actual m b p w',⟨rfl,f⟩,p,w',rfl,k⟩

end Rule30.CyclicScan.Coupled
