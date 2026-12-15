import Rule30.TwoFiveRateSimulation

/-!
Reading from the current position requires no original lengths or
absolute clock. Three adjacent bits at the front of each letter are
a complete alphabet. The cursor advances 24 sites west in 52 ticks.
-/
namespace Rule30.Two.Feedback.Five.Rate
open Control Recurrent Recurrent.Line Packet Routing Routing.Op Wall
set_option maxRecDepth 3500

structure Cursor where
  row : Row
  pos : Int

def Cursor.next (z : Cursor) : Cursor := ⟨run z.row 52,z.pos-24⟩

def Cursor.header (z : Cursor) :=
  (z.row (z.pos-13),z.row (z.pos-12),z.row (z.pos-11))

def Cursor.tag (z : Cursor) := z.row (z.pos+7)
def Cursor.mode (z : Cursor) := z.row (z.pos+2)

def symbol (l : Letter) :=
  let u := Maps.first (k₁ l)
  (u.testBit 6,u.testBit 7,u.testBit 8)

def marked (z : Cursor) (l : Letter) := z.header=symbol l

theorem single {z : Cursor} {l j : Letter} (a : marked z l) (b : marked z j) : l=j := by
  have p := Eq.trans a.symm b
  cases l <;> cases j <;> first | rfl | exact absurd p (by decide)

def Carries (z : Cursor) (d : Device) :=
  ∃ k s, Ready z.row k d s ∧ z.pos=origin d k

variable {z u v : Cursor} {f : Device} {l : Letter} {m n : Nat}

theorem Carries.header (a : Carries z f) {qs : List Nat}
    (q : f.tape=Maps.first (k₁ l)::qs) : marked z l := by
  obtain ⟨k,s,g,e⟩ := a
  obtain ⟨r,h,w⟩ := g.row
  have b := h.base
  have c := f.safe
  rw [q,List.all_cons,Bool.and_eq_true] at c
  rw [q,Dense.load] at b
  have d : Has r (-19) 19 (Maps.first (k₁ l)) := (readied (Dense.shielded c.1) b).1
  unfold marked symbol Cursor.header
  dsimp only
  rw [d 6 (by decide),d 7 (by decide),d 8 (by decide),w,e,origin,place,place,place]
  congr 3 <;> omega

theorem Carries.front (a : Carries z ((unit l).seq f)) : marked z l := by
  apply a.header (qs:=140453::Maps.first (k₂ l)::140453::f.tape)
  rfl

theorem Carries.next (a : Carries z ((unit l).seq f)) : Carries z.next f := by
  obtain ⟨k,s,g,e⟩ := a
  refine ⟨k,_,g.step,?_⟩
  rw [Cursor.next,e]
  dsimp only [origin,Device.turns]
  rw [Device.cost_seq,size]
  omega

inductive Field (l : Letter) : Cursor → Nat → Cursor → Prop where
  | endOf {z} (a : ¬marked z l) : Field l z 0 z
  | more {z n u} (a : marked z l) (b : Field l z.next n u) : Field l z (n+1) u

theorem Field.unique (a : Field l z m u) (b : Field l z n v) : m=n ∧ u=v := by
  induction a generalizing n v with
  | endOf h =>
    cases b with
    | endOf _ => exact ⟨rfl,rfl⟩
    | more a _ => exact False.elim (h a)
  | more p _ ih =>
    cases b with
    | endOf h => exact False.elim (h p)
    | more _ c =>
      obtain ⟨g,t⟩ := ih c
      exact ⟨congrArg Nat.succ g,t⟩

theorem Carries.field (a : Carries z (copies l n f)) (endAt : ∀ j, Carries j f → ¬marked j l) :
    ∃ u, Field l z n u ∧ Carries u f := by
  induction n generalizing z with
  | zero => exact ⟨z,.endOf (endAt z a),a⟩
  | succ n ih =>
    rw [copies] at a
    obtain ⟨u,g,d⟩ := ih a.next
    exact ⟨u,.more a.front g,d⟩

theorem Carries.record_start {w : Stock} (a : Carries z (record w)) :
    marked z .first ∨ marked z .second ∨ marked z .push := by
  obtain ⟨i,j⟩ := w
  cases i with
  | succ i =>
    rw [record,copies] at a
    exact .inl a.front
  | zero =>
    cases j with
    | succ j =>
      change Carries z ((unit .second).seq _) at a
      exact .inr (.inl a.front)
    | zero =>
      exact .inr (.inr (a.header (qs:=[140453,Maps.first (k₂ .push),140453]) rfl))

theorem Carries.ret_start {w : Stock} {e : Nat} (a : Carries z (ret w m e)) :
    marked z .both ∨ marked z .extra ∨ marked z .cross := by
  cases m with
  | succ m =>
    rw [ret,copies] at a
    exact .inl a.front
  | zero =>
    cases e with
    | succ e =>
      rw [ret,copies,copies] at a
      exact .inr (.inl a.front)
    | zero =>
      rw [ret,copies,copies] at a
      exact .inr (.inr a.front)

end Rule30.Two.Feedback.Five.Rate
