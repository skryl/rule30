import Rule30.TransitRouterWire

/-!
Install any finite list of program bits. Each stage supplies the
source and the clock of the next. Above each new program site only
a phase shift has occurred, so all previous stages remain live.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open HeadContact (Train)

def descend : Base → List Bool → Base
  | s,[] => s
  | s,b::bs => descend (s.child b) bs

def lag : Base → List Bool → Nat
  | _,[] => 0
  | s,b::bs => s.stage b+1+lag (s.child b) bs

variable (s : Base) (bs : List Bool)

theorem append (tail : List Bool) : s.descend (bs++tail)=(s.descend bs).descend tail := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,descend,descend,ih]

theorem bound :
    s.e.period*2^bs.length≤(s.descend bs).e.period ∧
      (s.descend bs).e.period≤s.e.period*4^bs.length := by
  induction bs generalizing s with
  | nil => simp [descend]
  | cons b bs ih =>
    have v := ih (s.child b)
    have c := s.child_rate b
    rw [descend,List.length_cons,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,
      ← Nat.mul_assoc,Nat.mul_right_comm s.e.period,Nat.mul_right_comm s.e.period  _ 4]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) v.1,
      Nat.le_trans v.2 (Nat.mul_le_mul_right _ (by omega))⟩

theorem preserved (t : Nat) :
    Matches (frame (s.descend bs).e.seed t) (frame s.e.seed (s.lag bs+t)) (s.e.site-1) := by
  induction bs generalizing s with
  | nil => rw [descend,lag,Nat.zero_add];exact .refl _ _
  | cons b bs ih =>
    rw [descend,lag,Nat.add_assoc (s.stage b+1)]
    have h : s.Live b (frame ((s.child b).descend bs).e.seed t)
        ((s.child b).lag bs+t) := ih (s.child b)
    exact h.suffix

theorem stage_live (b : Bool) (tail : List Bool) (t : Nat) :
    let g := s.descend bs
    g.Live b (frame (s.descend (bs++b::tail)).e.seed t) ((g.child b).lag tail+t) := by
  dsimp only
  rw [append,descend]
  exact ((s.descend bs).child b).preserved tail t

def Cell (s : Base) (b : Bool) (x : Row) :=
  x (s.j+1)=false ∧ x s.q=b ∧ frame x 1 s.q=(b ^^ x s.j) ∧
    frame x s.p s.q=b ∧ frame x s.p s.j= !x s.j ∧ frame x (s.p+1) s.q= !frame x 1 s.q

theorem Live.cell {s : Base} {b : Bool} {x : Row} {t : Nat}
    (h : s.Live b x t) (a : s.p ∣ t+1) : s.Cell b x := by
  obtain ⟨m,u⟩ := a
  have v := h.before u
  have z := (h.time s.p).before (n:=m+1) (by rw [Nat.mul_succ,← u];omega)
  refine ⟨v.1,v.2.2.1,by rw [s.gate x v.1,v.2.2.1],z.2.2.1,?_,?_⟩
  · rw [v.2.1,z.2.1,Junction.next]
    exact (show ∀ a b : Bool, (a ^^ !b)= !(a ^^ b) by decide) _ _
  rw [add,v.2.2.2.1,z.2.2.2.1,Junction.next]

theorem recurrent (b : Bool) (tail : List Bool) (t : Nat) :
    let g := s.descend bs
    let x := frame (s.descend (bs++b::tail)).e.seed t
    ∃ k<g.p, ∀ n : Nat, g.Cell b (frame x (k+g.p*n)) := by
  let g := s.descend bs
  let m := (g.child b).lag tail+t+1
  let k := (g.p-m%g.p)%g.p
  have v : g.p ∣ m+k := by
    have h := Nat.mod_lt m g.positive
    rw [Nat.dvd_iff_mod_eq_zero,show k=(g.p-m%g.p)%g.p by rfl,
      Nat.add_mod_mod,← Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.mod_self]
  refine ⟨k,Nat.mod_lt _ g.positive,fun n => ?_⟩
  apply ((s.stage_live bs b tail t).time (k+g.p*n)).cell
  change g.p ∣ (g.child b).lag tail+t+(k+g.p*n)+1
  rw [show (g.child b).lag tail+t+(k+g.p*n)+1=m+k+g.p*n by unfold m;omega]
  exact Nat.dvd_add v (Nat.dvd_mul_right _ _)

end Rule30.Transit.Router.Base
