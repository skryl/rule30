import Rule30.BobbinLogicReturnAnchorLoop

/-! Apply the anchor criterion to all three control words along an
arbitrary proposed cycle of the fifty-sweep counter compiler. The
cycle records each test outcome. Distinct cycles through a label
still have to agree on its program words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor.Counter
open Stack (Banks)
open Stack.Cycle (Paths incX incY decX decY xmark ymark)
set_option Elab.async false

inductive Op
| inc (left : Bool)
| dec (left positive : Bool)

def Op.paths : Op → Paths
  | .inc true => incX
  | .inc false => incY
  | .dec true b => decX b
  | .dec false b => decY b

def Op.target (u : Banks) : Op → Banks
  | .inc true => xmark u
  | .inc false => ymark u
  | .dec _ _ => u

def Op.front (q : Op) : Leg := ⟨q.paths.a,q.paths.b,[]⟩

def Op.center (q : Op) : Leg :=
  ⟨q.paths.c,q.paths.d,match q with | .inc true => [0] | _ => []⟩

def Op.back (q : Op) : Leg :=
  ⟨q.paths.e,q.paths.f,match q with | .inc false => [0] | _ => []⟩

theorem Op.sized (q : Op) : q.front.sized ∧ q.center.sized ∧ q.back.sized := by
  cases q with
  | inc i => cases i <;> exact ⟨rfl,rfl,rfl⟩
  | dec i j => cases i <;> cases j <;> exact ⟨rfl,rfl,rfl⟩

theorem localStep (q : Op) (u v : Banks) :
    Stack.Cycle.send q.paths u (q.target v) ↔
      q.front.applies u.front v.front ∧ q.center.applies u.center v.center ∧
        q.back.applies u.back v.back := by
  cases q with
  | inc i => cases i <;> rfl
  | dec i j => cases i <;> rfl

def chain : List Op → Banks → Banks → Prop
  | [],u,v => u=v
  | q::l,u,v => ∃b,Stack.Cycle.send q.paths u (q.target b) ∧ chain l b v

theorem lanes (l : List Op) (u v : Banks) :
    chain l u v ↔ steps (l.map Op.front) u.front v.front ∧
      steps (l.map Op.center) u.center v.center ∧ steps (l.map Op.back) u.back v.back := by
  induction l generalizing u with
  | nil =>
    cases u
    cases v
    simp [chain,steps]
  | cons q l ih =>
    simp only [chain,List.map_cons,steps]
    constructor
    · rintro ⟨b,e,g⟩
      obtain ⟨a,c,d⟩ := (localStep _ _ _).mp e
      obtain ⟨f,i,j⟩ := (ih b).mp g
      exact ⟨⟨_,a,f⟩,⟨_,c,i⟩,⟨_,d,j⟩⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
    exact ⟨⟨a,d,g⟩,(localStep _ _ _).mpr ⟨b,e,h⟩,(ih _).mpr ⟨c,f,i⟩⟩

def check (l : List Leg) (w : Tape) :=
  cuts l w ∧ Candidate (combine l) w

theorem regeneration (l : List Op) (u : Banks) :
    chain l u u ↔ check (l.map Op.front) u.front ∧
      check (l.map Op.center) u.center ∧ check (l.map Op.back) u.back := by
  have g (p : Op → Leg) (h : ∀q,(p q).sized) (w : Tape) :
      steps (l.map p) w w ↔ check (l.map p) w := by
    exact loop _ (by
      intro a m
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
      exact h q) w
  rw [lanes,g Op.front (fun q => q.sized.1),
      g Op.center (fun q => q.sized.2.1),g Op.back (fun q => q.sized.2.2)]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor.Counter
