import Rule30.CompassBellApertureGenerated

/-!
One fixed alarm for the five-rule family. The finite patch uses a
length-dependent stretch of unchanged background, then one 12-site
tile per input bit. The compiler neither simulates the source nor
searches for a first one. The proof relates six ordinary ticks to one
source step. It identifies the first mark, without claiming a decoder
of the entire source state from the evolving row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated
open List (replicate)

def layout (w : Symbols) := replicate (w.length+1) false++w
def code := Train.encode layout

theorem length (w : Symbols) : (code.data w).length=12*(2*w.length+1) := by
  have q (u : Symbols) : (u.flatMap Train.tile).length=12*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
      simp [Train.tile]
  simp only [code,Train.encode,layout,q,List.length_append,List.length_replicate]
  omega

theorem input (w : Symbols) (i : Nat) (a : i<w.length) :
    code.row w (↑(12*(w.length+1+i)+9:Nat))=w[i] := by
  have h : w.length+1+i<(layout w).length := by
    simp only [layout,List.length_append,List.length_replicate]
    omega
  rw [code,Train.installed,upper,Train.raw _ _ h]
  simp only [layout,List.getElem_append_right
    (show (replicate (w.length+1) false).length≤w.length+1+i by simp),
    List.length_replicate,Nat.add_sub_cancel_left]

theorem same_zero (i : Nat) : code.row (replicate i false)=board 3 (Train.stream []) := by
  rw [code,Train.installed,layout,List.replicate_append_replicate,Train.unchanged]

theorem first (i : Nat) (v : Symbols) :
    let w := replicate i false++true::v
    let j := 5*w.length+5*i+9
    FirstMark (source w) j ∧ FirstLit (code.row w) (6*j+1) := by
  dsimp only
  refine ⟨generated i v,?_⟩
  rw [code,Train.installed,layout,←List.append_assoc,List.replicate_append_replicate]
  rw [show 6*(5*(replicate i false++true::v).length+5*i+9)+1=
    30*((replicate i false++true::v).length+1+i)+25 by omega]
  exact Train.signal _ v

theorem quiet (i : Nat) : ¬station.eventually (code.row (replicate i false)) := by
  rw [code,Train.installed,layout,List.replicate_append_replicate]
  exact Train.quiet _

theorem split (u : Symbols) : (∃ n, u=replicate n false) ∨
    ∃ i v, u=replicate i false++true::v := by
  induction u with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b u ih =>
    cases b with
    | true => exact .inr ⟨0,u,rfl⟩
    | false =>
      rcases ih with ⟨n,rfl⟩|⟨i,v,rfl⟩
      · exact .inl ⟨n+1,by rw [List.replicate_succ]⟩
      exact .inr ⟨i+1,v,by rw [List.replicate_succ,List.cons_append]⟩

theorem timed {w : Symbols} {k : Nat} (q : FirstMark (source w) k) :
    FirstLit (code.row w) (6*k+1) := by
  rcases split w with ⟨n,rfl⟩|⟨i,v,rfl⟩
  · exact False.elim (unmarked n ⟨k,q.1⟩)
  obtain ⟨r,f⟩ := first i v
  rcases Nat.lt_trichotomy k (5*(replicate i false++true::v).length+5*i+9) with a|a|a
  · exact False.elim (r.2 _ a q.1)
  · rwa [a]
  exact False.elim (q.2 _ a r.1)

theorem during {w : Symbols} {k t : Nat} {c : State} (q : Clear (source w) k c)
    (h : t≤6*k) : ¬station.fires (run (code.row w) t) := by
  rcases split w with ⟨n,rfl⟩|⟨i,v,rfl⟩
  · exact fun b => quiet n ⟨t,b⟩
  obtain ⟨r,f⟩ := first i v
  have a : k≤5*(replicate i false++true::v).length+5*i+9 :=
    Nat.le_of_not_gt (fun b => q.quiet b r.1)
  exact f.2 _ (by omega)

def Rel (c : State) (x : Row) : Prop :=
  ∃ w k, Clear (source w) k c ∧ x=run (code.row w) (6*k)

def simulation : Simulation CTS.next Mark station where
  Rel := Rel
  finish := by
    rintro c x ⟨w,k,q,rfl⟩ h
    have e : FirstMark c 0 := ⟨h,fun i a => by omega⟩
    exact ⟨1,by rw [←run_add];exact (timed (q.transfer e)).1⟩
  advance := by
    rintro c x ⟨w,k,q,rfl⟩ h
    have a : Clear (source w) (k+1) (CTS.next c) := q.add (.step h (.done _))
    refine ⟨6,by decide,⟨w,k+1,a,by rw [←run_add,Nat.mul_succ]⟩,?_⟩
    intro t b
    rw [←run_add]
    exact during a (by omega)

theorem correct (w : Symbols) :
    Halts CTS.next target.marked (CTS.initial program (payload w)) ↔
      station.eventually (code.row w) :=
  simulation.correct ⟨w,0,.done _,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated
