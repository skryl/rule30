import Rule30.DoubleRelayContact

/-!
The literal X-zero cell controls both an instruction label at +2
and the next Y write at +34. Flipping just that cell reverses
both outcomes, for either exit and all four Y residues.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler Packet Plan.Packed

def window (a b z : Bool) := join 1 22 (word true a b) (if z then shard else 0)
def revise (x : Row) (e : Bool) : Row := if e then Recurrent.toggle x 20 else x
def mask (s : Nat) (e : Bool) := if e then s ^^^ (1 <<< 22) else s
def write (x : Row) := frame x 34

def Output (x : Row) (a b z : Bool) :=
  x 4=true ∧ x 20=z ∧ frame x 2 4=false ∧ frame x 2 20=z ∧
  low (frame x 2)=(!a) ∧ high (frame x 2)=(b ^^ a) ∧
  low (write x)=(a ^^ !z) ∧ high (write x)=(b ^^ (a && !z))

variable {x : Row} {r m y : Nat} {a b z : Bool}

theorem Ready.window (h : Ready x r m y) :
    Has x (-2) 70 (Contact.window (bit y) (bit (y/2)) (decide (r=0))) := by
  have g := h.gap
  obtain ⟨u,p,f,b⟩ := h
  have w : Has x (-2) 22 (word true (bit y) (bit (y/2))) := by
    intro i hi
    rw [f _ (by unfold aim;omega),p.body _ (by omega),show ((-2:Int)+↑i+2).toNat=i by omega]
  apply w.append (m:=48)
  cases r
  · exact b
  rename_i r
  rw [decide_eq_false (by omega),if_neg (by decide)]
  intro i hi
  rw [Nat.zero_testBit,g _ (by omega) (by unfold aim;omega)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
private theorem table (a b z e : Bool) :
    let s := mask (window a b z) e
    let k := z ^^ e
    s.testBit 6=true ∧ s.testBit 22=k ∧
    (evolve s 2).testBit 6=false ∧ (evolve s 2).testBit 22=k ∧
    (evolve s 2).testBit 1=(!a) ∧ (evolve s 2).testBit 0=(b ^^ a) ∧
    (evolve s 34).testBit 1=(a ^^ !k) ∧ (evolve s 34).testBit 0=(b ^^ (a && !k)) := by
  decide +revert +kernel

theorem gate (h : Has x (-2) 70 (window a b z)) (e : Bool) :
    Output (revise x e) a b (z ^^ e) := by
  have p : Has (revise x e) (-2) 70 (mask (window a b z) e) := by
    cases e
    · exact h
    exact Recurrent.changed h 22
  have f := p.after (m:=23) 2 (by decide)
  have g := p.after (m:=2) 34 (by decide)
  have v := table a b z e
  dsimp only at v
  rw [p 6 (by decide),p 22 (by decide),f 6 (by decide),f 22 (by decide),
      f 1 (by decide),f 0 (by decide),g 1 (by decide),g 0 (by decide)] at v
  exact v

theorem Ready.open (h : Ready x r m y) :
    Output x (bit y) (bit (y/2)) (decide (r=0)) := by
  simpa only [revise,Bool.false_eq_true,if_false,Bool.xor_false] using gate h.window false

theorem Ready.reversed (h : Ready x r m y) :
    Output (Recurrent.toggle x 20) (bit y) (bit (y/2)) (!decide (r=0)) := by
  simpa only [revise,if_true,Bool.xor_true] using gate h.window true

theorem Output.command (h : Output x (bit y) (bit (y/2)) z) :
    frame x 2 20=z ∧ raw (write x)=(y+(!z).toNat)%4 := by
  obtain ⟨_,_,_,e,_,_,u,v⟩ := h
  refine ⟨e,?_⟩
  rw [raw,u,v,number]
  cases z <;> by_cases p : y%2=1 <;> by_cases q : y/2%2=1 <;>
    simp [bit,p,q] <;> omega

/-- The intervention changes one test input, its PC and the subsequent
arithmetic. No other initial site changes. -/
theorem branch (h : Ready x r m y) :
    let v := Recurrent.toggle x 20
    (∀ j, v j≠x j ↔ j=20) ∧
    (frame x 2 20=decide (r=0) ∧ raw (write x)=(y+(!decide (r=0)).toNat)%4) ∧
    (frame v 2 20=(!decide (r=0)) ∧ raw (write v)=(y+(decide (r=0)).toNat)%4) := by
  have g := h.reversed.command
  rw [Bool.not_not] at g
  exact ⟨Recurrent.toggle_one x 20,h.open.command,g⟩

theorem Ready.reloaded (h : Ready x (r+1) m y) :
    low (frame x 512)=low (write x) ∧ high (frame x 512)=high (write x) := by
  obtain ⟨u,p,f,_⟩ := h.step
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h.open
  rw [low,high,f _ (by unfold aim;omega),f _ (by unfold aim;omega)]
  change low u=_ ∧ high u=_
  rw [p.body.bits.2.1,p.body.bits.2.2,(digits y).1,(digits y).2,a,b]
  simp

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
