import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReaderTag

/-!
The first output tape supplies the second operand. A fixed finite
spacetime test detects emptiness through two steps. The terminal
command is on an ordinary Rule 30 cell, with no phase calculation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Reader

variable {p : CTS.Program} {f : Tape → Tape} {n B : Nat}

def writes (p : CTS.Program) (r : Fin p.size) (b : Bool) :=
  b && !(p.rules r).isEmpty

theorem suffix (b : Bool) (w : List Bool) :
    code (b::w)=2*code w+(!b).toNat := by
  simp [code,inv,number,Nat.add_comm]

theorem written (p : CTS.Program) (r : Fin p.size) (b : Bool) :
    (b && (payload p r != 0))=writes p r b := by
  rw [writes]
  apply congrArg (b && ·)
  apply Bool.eq_iff_iff.mpr
  simp [Ne,sign]

theorem nextEmpty (r : Fin p.size) (b : Bool) (w : List Bool) :
    CTS.halted (CTS.next (p:=p) ⟨r,b::w⟩) ↔ code w=1 ∧ writes p r b=false := by
  cases b <;> simp [CTS.halted,CTS.next,writes,nil]

theorem nextCode (r : Fin p.size) (b : Bool) (w : List Bool) :
    code (CTS.next (p:=p) ⟨r,b::w⟩).tape=
      code w+2^w.length*(if writes p r b then payload p r else 0) := by
  rw [←written]
  cases b
  · simp [CTS.next]
  have h : (if payload p r != 0 then payload p r else 0)=payload p r := by
    by_cases z : payload p r=0 <;> simp [z]
  simp only [CTS.next,if_true,Bool.true_and,h]
  simp [payload,code,inv,append]

theorem alive {s : CTS.Config p} (h : Supports f n B (code s.tape) (payload p s.phase)) :
    bit (row f n B) B 1=false ↔ CTS.halted s := by
  rw [front h (show 1≤code s.tape from positive _)]
  simp only [bne_eq_false_iff_eq,CTS.halted,eq_comm (a:=1),nil]

theorem twice {s : CTS.Config p} (h : Supports f n B (code s.tape) (payload p s.phase)) :
    stop2 (row f n B) B=true ↔ CTS.halted (CTS.next s) := by
  cases s with
  | mk r w =>
    cases w with
    | nil =>
      have v := (alive (s:=⟨r,[]⟩) h).mpr rfl
      simp [stop2,v,CTS.halted,CTS.next]
    | cons b w =>
      change Supports f n B (code (b::w)) (payload p r) at h
      rw [suffix] at h
      have l : 1≤code w := positive _
      rw [stop2,front h (by omega),quotient h l,control h l,nextEmpty]
      rw [show (1 != 2*code w+(!b).toNat)=true from bne_iff_ne.mpr (by omega)]
      by_cases z : code w=1
      · simp [z,written]
      simp [Ne.symm z,z]

structure Signal (x : Row) (B : Nat) (s : CTS.Config p) : Prop where
  register : ∀r≤code s.tape,bit x B r=(r != code s.tape)
  first : bit x B 1=false ↔ CTS.halted s
  second : stop2 x B=true ↔ CTS.halted (CTS.next s)
  decision : ∀b w,s.tape=b::w →
    (∀r<code w,waiting x B r=true ∧ fire x B r=false) ∧
    waiting x B (code w)=false ∧ fire x B (code w)=writes p s.phase b

theorem signal {s : CTS.Config p} (h : Supports f n B (code s.tape) (payload p s.phase)) :
    Signal (row f n B) B s := by
  refine ⟨fun _ l => front h l,alive h,twice h,?_⟩
  intro b w e
  rw [e,suffix] at h
  rw [←written]
  exact paired h

end Reader

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
