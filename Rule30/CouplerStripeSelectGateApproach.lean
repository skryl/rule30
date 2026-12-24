import Rule30.CouplerStripeSelectGatePad

/-! Advance just the ten leading cells to the last eight ticks. No assumption is needed past the five-cell inlet. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

variable {x y : Row} {i : Int} {n : Nat} {f : Table} {c p : Bool}

def arrival (x : Row) (i : Int) (n : Nat) :=
  Trail.fly (Trail.bits x (port i n)) (delay n-8)

theorem transport (h : Dock x (build y i f n) (port i n) c) (l : 0≤i)
    (t : Nat) (e : t≤delay n-8) :
    Match (right x t) (port i n-2*↑t) (Trail.fly (Trail.bits x (port i n)) t) 10 := by
  have a := large n
  induction t with
  | zero => rw [Switch.Register.start,Trail.fly];simpa using Trail.packedAt x (port i n)
  | succ t ih =>
    rw [Trail.fly,show port i n-2*↑(t+1:Nat)=port i n-2*↑t-2 by omega]
    apply Trail.front (ih (by omega))
    · exact idle h l t _ (by unfold port;omega) (by omega)
    exact idle h l t _ (by unfold port;omega) (by omega)

theorem shiftTwo (v : Nat) (b a : Bool) (h : Trail.phase b a v=true) :
    ∃ z,Trail.fly v 2=slot b a z := by
  cases b <;> cases a <;> simp [Trail.phase] at h
  · rcases h with h|h <;> subst v <;> decide
  · rcases h with h|h <;> subst v <;> decide
  · subst v;decide
  subst v;decide

theorem identify (h : Dock x (build y i f n) (port i n) c)
    (a : x (port i n+2)=p) (d : x (port i n+3)=p) (e : x (port i n+4)=false) :
    ∃ z,arrival x i n=slot c p z := by
  let v : Fin 1024 := ⟨Trail.bits x (port i n),Plan.Packed.pack_lt _ _⟩
  rw [arrival,show delay n-8=10+4*(11+16*n)+2 by unfold delay;omega,Trail.flyAdd]
  apply shiftTwo _ c p
  apply Trail.march v c p _ _
  change Trail.inlet c p (Trail.bits x (port i n))=true
  have g := Trail.packedAt x (port i n)
  rw [Trail.inlet,←g 0 (by decide),←g 1 (by decide),←g 2 (by decide),
    ←g 3 (by decide),←g 4 (by decide)]
  simp [h.command.1,h.command.2,a,d,e]

end Rule30.WriteChain.Select.Gate
