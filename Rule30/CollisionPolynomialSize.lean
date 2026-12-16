import Rule30.CollisionPolynomialTrack

/-! The threshold, stripe and width are chosen without the signs,
the factor values, their partial products or the counter values. -/
namespace Rule30.Collision.Polynomial
open HiddenTile.Ivy.Fifo (Word)

theorem size_add (p q : Poly) : size (p++q)=size p+size q := by
  induction p with
  | nil => simp [size]
  | cons a p ih =>
    simp only [size,List.map_cons,List.cons_append,List.sum_cons] at *
    rw [ih];omega

def Unary (p : Poly) := ∀a∈p,a.factors.length=1

theorem tail {a : Term} {p : Poly} (h : Unary (a::p)) : Unary p :=
  fun b hb => h b (List.mem_cons_of_mem a hb)

theorem line {a : Term} {p : Poly} (h : a.factors.length=1) (u : Unary p) :
    size (p.map (a.times ·))=22*p.length := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have s := u b (by simp)
    rw [List.map_cons,show size (a.times b::p.map (a.times ·))=
      5*(a.times b).factors.length+12+size (p.map (a.times ·)) by rfl,ih (tail u),
      Term.times,List.length_append,h,s,List.length_cons]
    omega

theorem rectangle {p q : Poly} (u : Unary p) (v : Unary q) :
    size (times p q)=22*(p.length*q.length) := by
  induction p with
  | nil => simp [times,size]
  | cons a p ih =>
    rw [show times (a::p) q=q.map (a.times ·)++times p q by rfl,size_add,
      line (u a (by simp)) v,ih (tail u),List.length_cons,Nat.succ_mul p.length];omega

theorem Track.unary (u v : Word) : Unary (Track.material u v) := by
  intro a h
  rcases List.mem_append.mp h with h|h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> rfl

theorem Track.geometry (u v : Word) :
    size (square (Track.material u v))=22*((u.length+v.length)*(u.length+v.length)) := by
  rw [square,rectangle (Track.unary u v) (Track.unary u v)]
  simp [Track.material,Track.signs]

theorem Track.common (u v a b : Word) (h : u.length+v.length=a.length+b.length) :
    west (Track.material u v)=west (Track.material a b) ∧
    east (Track.material u v)=east (Track.material a b) ∧
    ring (Track.material u v)=ring (Track.material a b) := by
  apply equalSize
  rw [Track.geometry,Track.geometry,h]

end Rule30.Collision.Polynomial
