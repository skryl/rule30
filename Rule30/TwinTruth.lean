import Rule30.TwinCore

namespace Rule30.Twin
open RingScan RingScan.Carry

theorem first (p : Op) (t : Mask) (v : Bool) :
    (read p t v 1).x.bit=(!p.a) ∧ (read p t v 1).y.bit=(!p.a) ∧
    (read p t v 1).z.bit=(!p.a ^^ v) := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases v <;> exact ⟨rfl,rfl,rfl⟩

theorem operand (p : Op) (t : Mask) (v : Bool) :
    (read p t v 8).x.bit=p.diff ∧ (read p t v 8).y.bit=(!t.first) := by
  rcases p with ⟨a,b,c⟩
  rcases t with ⟨h,e,m,d⟩
  cases a <;> cases b <;> cases h <;> exact ⟨rfl,rfl⟩

theorem bridge20 (p : Op) (t : Mask) (v : Bool) :
    read p t v 20=link p.diff (effective p t v) := by
  rcases p with ⟨a,b,c⟩
  rcases t with ⟨h,e,m,d⟩
  cases a <;> cases b <;> cases v <;> cases h <;> cases m <;>
    simp [read,cross,patch,later,code,ready,link,Op.diff,effective,Carry.next,Carry.bit]

theorem middle (g e d s : Bool) :
    (mid g e d s 1).x.bit=g ∧ (mid g e d s 7).y.bit=(!(g || e)) ∧
    mid g e d s 10=ready (s || !d) := by
  cases g <;> cases e <;> cases d <;> cases s <;> exact ⟨rfl,rfl,rfl⟩

theorem ending (c s : Bool) : finish c s 12=ready (s ^^ c) := by
  cases c <;> cases s <;> rfl

end Rule30.Twin
