import Rule30.ForwardLoomBeamTag

/-! Use precisely the same initial field on the two inputs,
apart from site 5 of the first station. Silence is permanent
on the live input. A positive first start is exact even on this
one-bit variant with no second inverse computation. -/
namespace Rule30.ForwardLoom.Beam.Tag
open HiddenTile.Holly.Home.Nine
open Selvedge.Tag (amount data)
open Bobbin (halt stride)

def field (d m w p : Nat) : Row := invert (board d m true w p) (loc w p 5)

variable {d m w p r t : Nat}

theorem bit (d m w p : Nat) :
    board d m true w p (loc w p 5)=true ∧ field d m w p (loc w p 5)=false ∧
    ∀j,j≠loc w p 5 → field d m w p j=board d m true w p j := by
  have h := transfer (bounded d m true) (t:=0) (j:=5) (w:=w) (Nat.le_refl p) (by omega)
  rw [copy,Time,Nat.sub_self,show dist w 0=0 by rfl,Nat.add_zero,run,run] at h
  have e := h.trans (Selvedge.Tag.patch _ _ _).2.2
  rw [board,e]
  exact ⟨rfl,by rw [field,invert,if_pos rfl,board,e];rfl,fun _ u => if_neg u⟩

theorem upper (d m w p : Nat) : cap (field d m w p) (10-↑(dist w p)) := by
  intro j b
  rw [field,invert,if_neg (by unfold loc;omega)]
  exact (arrives (bounded _ _ _) _ _).2 _ b

theorem copyAt (a : r≤p) (d m w : Nat) (j : Int) (b : ↑t-↑w≤j) :
    run (station (field d m w p) w r) (Time w p r+t) j=run (data d m false) t j := by
  rw [run_add]
  apply light_cone
  intro k l _
  have z := (upper d m w p).send w (p-r) 0 (loc w p k) (by unfold loc;omega)
  rw [Nat.zero_add,run,←Time,show loc w p k+↑(Time w p r)=loc w r k by
    have := total w a;unfold loc;omega] at z
  have v := transfer (bounded d m true) (t:=0) (j:=k) (w:=w) (Nat.le_refl p) (by omega)
  rw [copy,Time,Nat.sub_self,show dist w 0=0 by rfl,Nat.add_zero,run,run] at v
  rw [viewAt,z]
  by_cases q : k=5
  · subst k
    rw [(bit _ _ _ _).2.1,
      (Selvedge.Tag.patch _ _ _).2.2]
  rw [
    (bit _ _ _ _).2.2 _ (by unfold loc;omega),board,v,Selvedge.Tag.single _ _ _ q]

theorem arrival (d m w p t : Nat) (j : Int) (h : ↑t-↑w≤j) :
    run (field d m w p) (dist w p+t) j=run (data d m false) t j := by
  have z := copyAt (Nat.zero_le p) d m w j h
  rwa [viewAt,Time,Nat.sub_zero,loc,show dist w 0=0 by rfl,Int.natCast_zero,Int.sub_zero] at z

theorem answers (d m : Nat) (b : 1600≤w) (c : t+4964≤dist w p+w) :
    (found (field d m w p) t ↔ signal d m false w p t) ∧
    (detector.fires (run (field d m w p) t) ↔ signal d m false w p t) := by
  by_cases h : t<dist w p
  · have e (u : Fin 10) : run (field d m w p) (dist w p+(700+u.val)) sensor=false := by
      rw [arrival _ _ _ _ _ _ (by unfold sensor;omega)]
      simpa using (Selvedge.Tag.starts d m false).blank 0 (Nat.zero_le _) u
    have q := early (upper _ _ _ _) e h
    have v : ¬signal d m false w p t := by rintro ⟨_,u,_⟩;omega
    exact ⟨iff_of_false q.1 v,iff_of_false q.2 v⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have z : found (field d m w p) (dist w p+s) ↔ found (data d m false) s := by
    have e (k : Nat) (a : k<4096) : run (field d m w p) (dist w p+s+k) sensor=
        run (data d m false) (s+k) sensor := by
      rw [Nat.add_assoc,arrival _ _ _ _ _ _ (by unfold sensor;omega)]
    exact ⟨fun h k a => (e k a).symm.trans (h k a),fun h k a => (e k a).trans (h k a)⟩
  have r : detector.fires (run (field d m w p) (dist w p+s)) ↔
      detector.fires (run (data d m false) s) := by
    rw [fires,fires]
    have e (j : Int) (a : -4180≤j) :
        run (field d m w p) (dist w p+s) (-784+j)=run (data d m false) s (-784+j) :=
      arrival _ _ _ _ _ _ (by omega)
    exact ⟨fun h j a c => (e j a).symm.trans (h j a c),fun h j a c => (e j a).trans (h j a c)⟩
  rw [z,r,(Selvedge.Tag.alarm _ _ _ _).1,(Selvedge.Tag.alarm _ _ _ _).2,signal]
  simp

theorem first (h : halt d<m) (b : 24574+(stride*halt d+952)+4964≤w) (u : t≤date d w p) :
    (found (field d m w p) t ↔ t=date d w p) ∧
    (detector.fires (run (field d m w p) t) ↔ t=date d w p) := by
  have z := answers d m (w:=w) (p:=p) (t:=t) (by omega) (by unfold date at u;omega)
  rw [z.1,z.2,and_self]
  constructor
  · rintro ⟨_,rfl,k,_,rfl,e⟩
    have := ((Selvedge.Tag.absent _ _ _).mp e).2
    unfold date stride at *
    omega
  exact fun e => ⟨_,e,halt d,h,rfl,(Selvedge.Tag.absent _ _ _).mpr ⟨rfl,Nat.le_refl _⟩⟩

end Rule30.ForwardLoom.Beam.Tag
