import Rule30.CompassBellApertureSevenWellRounds

/-!
One generated token occupies a binary active head at phase zero
or one. Either can be redirected to the other's appendant, with
no other change to the CTS tape or phase.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (binary)

variable {P : Profile}

abbrev Config (σ : Engine P) := CTS.Config (scanner σ).program

variable (σ : Engine P)

def port (b : Bool) := (scanner σ).slot ((scanner σ).position 0 (ticket b))
def send (b : Bool) :=
  [dc 28 (binary b true) (binary b true)]

def Fires (b : Bool) (c : Config σ) :=
  c.phase=port σ b ∧ c.tape.head?=some true ∧
    (scanner σ).program.rules c.phase=(scanner σ).encode (send b)

def choose (b e : Bool) (c : Config σ) : Config σ :=
  if e then
    ⟨⟨(c.phase.val+1)%(scanner σ).program.size,
      Nat.mod_lt _ (scanner σ).program.positive⟩,
      c.tape.tail++(scanner σ).program.rules (port σ (!b))⟩
  else CTS.next c

def Exposure (b e : Bool) (a d : Config σ) :=
  ∃ i c j, (scanner σ).Clear a i c ∧ Fires σ b c ∧
    (scanner σ).Clear (choose σ b e c) j d

variable {σ} {a d f : Config σ} {b e : Bool} {n : Nat}

theorem Fires.mark (p : Fires σ b a) : (scanner σ).Mark a ↔ b=true := by
  constructor
  · intro h
    have l := ((scanner σ).decode 0 (ticket b)).2
    rw [show (scanner σ).slot _=(scanner σ).slot ((scanner σ).position 0 (ticket true))
        from p.1.symm.trans h.1,((scanner σ).decode 0 (ticket true)).2] at l
    exact (Token.ticket.inj l).symm
  rintro rfl
  exact ⟨p.1,p.2.1⟩

theorem Exposure.before (h : Exposure σ b e d f) (p : (scanner σ).Clear a n d) :
    Exposure σ b e a f := by
  obtain ⟨_,c,_,x,y,z⟩ := h
  exact ⟨_,c,_,p.add x,y,z⟩

theorem Exposure.after (h : Exposure σ b e a d) (p : (scanner σ).Clear d n f) :
    Exposure σ b e a f := by
  obtain ⟨_,c,_,x,y,z⟩ := h
  exact ⟨_,c,_,x,y,z.add p⟩

variable (σ b e)

private theorem appended (w : Bits) :
    let t := scanner σ
    let i := t.position 0 (ticket b)
    choose σ b e (t.raw i (true::w))=t.raw (i+1) (w++t.encode (send (b ^^ e))) := by
  dsimp only
  cases e
  · rw [choose,if_neg (by decide),Table.one,if_pos rfl,Table.rule,Bool.xor_false]
    rfl
  rw [choose,if_pos rfl,port,Table.rule,Bool.xor_true]
  simp only [Table.raw,List.tail_cons]
  congr 1
  exact Fin.ext (Nat.mod_add_mod _ _ _)

theorem process (w : Tape) :
    Exposure σ b e ((scanner σ).state 0 (ticket b::w))
      ((scanner σ).state 0 (w++send (b ^^ e))) := by
  let t := scanner σ
  let i := t.position 0 (ticket b)
  let m := t.width (ticket b)-t.addr (ticket b)-1
  let z := List.replicate m false++t.encode w
  refine ⟨t.addr (ticket b),t.raw i (true::z),m,?_,⟨rfl,rfl,t.rule 0 (ticket b)⟩,?_⟩
  · simp only [Table.state,Table.encode,List.flatMap_cons,Table.token,List.append_assoc,
      List.cons_append]
    exact t.zeros _ _ _
  rw [appended]
  have h := t.zeros (i+1) m (t.encode w++t.encode (send (b ^^ e)))
  have l : i+1+m=t.boundary 0+t.width (ticket b) := by
    have := t.spacing (ticket b)
    unfold i m Table.position
    omega
  rw [l] at h
  unfold Table.raw at h
  rw [t.fresh,show t.delta (ticket b)=0 by rfl,Fin.zero_add] at h
  rw [show z=List.replicate m false++t.encode w from rfl,List.append_assoc]
  change t.Clear _ m (t.state 0 (w++send (b ^^ e)))
  rw [Table.state,show t.encode (w++send (b ^^ e))=t.encode w++t.encode (send (b ^^ e))
    by simp [Table.encode]]
  exact h

end Rule30.Watched.Control.Seven.Edge.Well
