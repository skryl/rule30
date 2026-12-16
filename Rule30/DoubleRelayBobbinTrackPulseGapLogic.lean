import Rule30.DoubleRelayBobbinTrackPulseGapPulse

/-! A local two-input operation. The first computation writes OR and
NAND on adjacent sites. Both results influence the next visit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
open ForwardLoom.B75.Pulse (valid packet bits)
set_option Elab.async false

def operands (x : Row) (a b : Bool) :=
  x 3=true ∧ x 4=a ∧ x 5=b ∧ x 6=false ∧ x 7=false

def patch (a b : Bool) (y : Row) : Row := fun i =>
  if i=3 then true else if i=4 then a else if i=5 then b else
  if i=6 ∨ i=7 then false else y i

theorem placed (p : Plan) (a b : Bool) (y : Row) :
    operands (p.board (patch a b y)) a b := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem common (p : Plan) (a b c d : Bool) (y : Row) (i : Int) (u : i≠4) (v : i≠5) :
    p.board (patch a b y) i=p.board (patch c d y) i := by
  simp [board,patch,u,v]

variable {p : Plan} {x : Row} {t : Nat} {a b : Bool}

theorem outputs (g : p.Installed x) (q : p.ask t=true) (h : operands (run x t) a b) :
    run x (t+2) 3=(a || b) ∧ run x (t+2) 4=(!(a && b)) ∧
    run x (t+2) 5=true ∧ run x (t+3) 2=(a || b) := by
  obtain ⟨_,z,e⟩ := gate g q
  obtain ⟨m,u,v,w,l⟩ := h
  rw [z,e,data,m,u,v,Bool.true_and]
  refine ⟨rfl,?_,?_,rfl⟩
  · change localRule
      (localRule (run x t 2) (run x t 3) (run x t 4))
      (localRule (run x t 3) (run x t 4) (run x t 5))
      (localRule (run x t 4) (run x t 5) (run x t 6))=_
    rw [m,u,v,w,((ordinary p x).primary g q).2]
    cases a <;> cases b <;> rfl
  · change localRule
      (localRule (run x t 3) (run x t 4) (run x t 5))
      (localRule (run x t 4) (run x t 5) (run x t 6))
      (localRule (run x t 5) (run x t 6) (run x t 7))=_
    rw [m,u,v,w,l]
    cases a <;> cases b <;> rfl

theorem equal (g : p.Installed x) (r : p.pair=true) (q : p.ask t=true)
    (h : operands (run x t) a b) : mark (run x) (t+8) ↔ a=b := by
  obtain ⟨m,u,v,w,_⟩ := h
  rw [again g q,block,data,m,u,v,w,r]
  cases a <;> cases b <;> decide

theorem intervened (g : p.Installed x) (r : p.pair=true) (q : p.ask t=true)
    (h : operands (run x t) a b) (c : Bool) :
    mark (changed x t c) (t+8) ↔ c=false ∨ (a=true ∧ b=true) := by
  obtain ⟨f,z,_⟩ := alternate g q c
  obtain ⟨u,v⟩ := f.latch z q
  obtain ⟨_,d,e,_⟩ := outputs g q h
  have launch : valid (c && !(a && b)) 1 (packet (changed x t c (t+2))) := by
    rw [packet,u,v,untouched x t c 4 (by decide),untouched x t c 5 (by decide),
      d,e,changed,trial.atDate,write,if_pos rfl]
    cases a <;> cases b <;> cases c <;> rfl
  rw [f.again z q,r,f.answer z q launch]
  cases a <;> cases b <;> cases c <;> decide

theorem choice (g : p.Installed x) (r : p.pair=true) (q : p.ask t=true)
    (h : operands (run x t) a b) (c : Bool) :
    p.arrive (changed x t c) t=if !c || (a && b) then t+8 else t := by
  obtain ⟨f,z,_⟩ := alternate g q c
  have e := (f.again z q).symm.trans (intervened g r q h c)
  rw [arrive]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  simp only [e]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
