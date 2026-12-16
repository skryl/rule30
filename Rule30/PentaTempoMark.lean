import Rule30.PentaTempo

/-! A prefix of the high-position queue is also a prefix of the raw
queue up to intervening zeros. The first unconsumed raw suffix is
retained before all new children. That order gives the mark's exact
date, including the two zeros written after a residue-three mark. -/
namespace Rule30.Penta.Tempo
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
open Binary (source children)
set_option Elab.async false

variable {P u v x : Tape} {p q r : Digit} {w : Word} {B : Nat}

theorem split (c : Digit) (h : scan c w=⟨p,u++v⟩) :
    ∃l z : Word,w=l++z ∧ (scan c l).ones=u ∧ scan (scan c l).write z=⟨p,v⟩ := by
  induction w generalizing c u with
  | nil =>
    cases u with
    | nil => exact ⟨[],[],rfl,rfl,h⟩
    | cons => simp [scan] at h
  | cons b w ih =>
    cases u with
    | nil => exact ⟨[],b::w,rfl,rfl,h⟩
    | cons j u =>
      cases b
      · obtain ⟨l,z,e,f,g⟩ := ih (u:=j::u) (c+1) h
        exact ⟨false::l,z,by rw [e];rfl,f,g⟩
      have e : c=j ∧ scan (c+1) w=⟨p,u++v⟩ := by
        generalize g : scan (c+1) w=s
        rw [scan,g] at h
        cases s
        simp [ForwardLoom.Bobbin.Fifo.pre] at h
        simp [h]
      obtain ⟨l,z,d,f,g⟩ := ih _ e.2
      refine ⟨true::l,z,by rw [d];rfl,?_,g⟩
      change c::(scan (c+1) l).ones=j::u
      rw [f,e.1]

theorem Here.written (h : Here P w p (u++v) B) :
    ∃t z,line (source P) w t=z++children P u ∧
      scan (phase t) z=⟨p,v⟩ ∧ t+z.length=B := by
  obtain ⟨t,e,f⟩ := h
  obtain ⟨l,z,d,a,b⟩ := split (u:=u) (v:=v) (phase t) e
  have k := Binary.sweep d
  rw [a] at k
  rw [scan.write] at b
  rw [d,List.length_append] at f
  exact ⟨t+l.length,z,k,b,by omega⟩

theorem Here.prefix (h : Here P w p (u++v) B) (e : send P p u=⟨q,x⟩) :
    Here P w q (v++x) (B+cost P u) := by
  obtain ⟨t,z,d,a,b⟩ := h.written
  refine ⟨t,?_,?_⟩
  · rw [Binary.read,d,scan.append,a,Binary.sent]
    dsimp only
    rw [e]
    rfl
  rw [d,List.length_append,cost_eq]
  omega

theorem keySuffix (P : Tape) (g : ∃a, u=a++(0::shift r 0)) (hr : r=0 ∨ r=3) :
    ∃z,children P u=z++[decide (r=0),false,false,false,false] := by
  obtain ⟨a,rfl⟩ := g
  rw [children,List.flatMap_append]
  rcases hr with rfl|rfl
  · exact ⟨children P a,rfl⟩
  refine ⟨children P a++[true,false],?_⟩
  rw [List.append_assoc]
  rfl

theorem Here.mark (h : Here P w 0 (u++v) B)
    (g : ∃a, u=a++(0::shift r 0)) (hr : r=0 ∨ r=3) :
    (line (Binary.source P) w (B+cost P u-5)).head?=some (decide (r=0)) := by
  obtain ⟨t,z,d,_,b⟩ := h.written
  obtain ⟨x,e⟩ := keySuffix P g hr
  rw [e,←List.append_assoc] at d
  have y := Binary.sweep d
  have l : B+cost P u-5=t+(z++x).length := by
    rw [cost_eq,e,List.length_append,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  rw [l,y]
  rfl

theorem beatSuffix (P : Tape) {b : Bool}
    (g : ∃a,u=a++(0::shift 3 0)++(if b then [] else List.replicate 5 3)) :
    ∃z,children P u=z++[b,false,false,false,false,false,false] := by
  obtain ⟨a,rfl⟩ := g
  rw [List.append_assoc,children,List.flatMap_append]
  cases b
  · refine ⟨children P a++[true,false,false,false,false],?_⟩
    rw [List.append_assoc]
    rfl
  exact ⟨children P a,rfl⟩

theorem Here.beat {b : Bool} (h : Here P w 0 (u++v) B)
    (g : ∃a,u=a++(0::shift 3 0)++(if b then [] else List.replicate 5 3)) :
    (line (Binary.source P) w (B+cost P u-7)).head?=some b := by
  obtain ⟨t,z,d,_,c⟩ := h.written
  obtain ⟨x,e⟩ := beatSuffix P g
  rw [e,←List.append_assoc] at d
  have y := Binary.sweep d
  have l : B+cost P u-7=t+(z++x).length := by
    rw [cost_eq,e,List.length_append,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  rw [l,y]
  rfl

end Rule30.Penta.Tempo
