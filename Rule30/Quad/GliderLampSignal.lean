import Rule30.Quad.GliderLampTrace
import Rule30.Quad.GliderLampWord

/-! The eight-bit word 01000010 on absolute site 1. The pattern
starts exactly one tick after a positive spatial alarm. -/
namespace Rule30.Quad.Glider.Lamp
open FastReturn
open Branch (valid output)

def flash (x : Row) (t : Nat) :=
  ∀ k : Fin 8, run x (t+k.val) 1=(66:Nat).testBit k.val

def seen (x : Row) := ∃ t,flash x t

private def possible (s k : Nat) (b : Bool) :=
  (if k+11≤s then pre (s-k) else
   if s≤k then Latched.read (Latched.answer b) (k-s) else
   if k+7=s ∨ k+6=s then true else (66:Nat).testBit k)=(66:Nat).testBit k

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
private theorem absent : ∀ s : Fin 468, ∀ b : Bool, ¬∀ k : Fin 8,
    possible (s.val+1) k.val b := by
  unfold possible
  decide +kernel

private theorem before {x : Row} {h m t : Nat} {b : Bool} (p : Ready (run x h) m b)
    (room : 3*h+46≤m) (e : t<h+10*m) : ¬flash x t := by
  intro f
  let s := h+10*m-t
  have z : h+10*m=t+s := by unfold s;omega
  by_cases small : s≤468
  · apply absent ⟨s-1,by omega⟩ b
    intro k
    have w := f k
    unfold possible
    simp only [show s-1+1=s by omega]
    split
    · rw [early p room (by omega)] at w
      rwa [show s-k.val=h+10*m-(t+k.val) by omega]
    split
    · rw [late p (by omega)] at w
      rwa [show k.val-s=t+k.val-(h+10*m) by omega]
    split
    · rw [pair p (by omega) (by omega)] at w
      exact w
    rfl
  have cert : ∀ j : Fin 14, ¬∀ k : Fin 8,
      ether (9*(490+j.val-k.val)-7)=(66:Nat).testBit k.val := by decide +kernel
  apply cert ⟨s%14,by omega⟩
  intro k
  have w := f k
  rw [early p room (by omega),pre,if_pos (by omega)] at w
  rw [←w,ether,ether]
  dsimp only
  congr 1
  omega

theorem handoffSignal {x : Row} {h m : Nat} {b : Bool} (p : Ready (run x h) m b)
    (room : 3*h+46≤m) (t : Nat) :
    flash x t ↔ h+10*m≤t ∧ (t-(h+10*m))%17=1 ∧ b=true := by
  by_cases e : t<h+10*m
  · simp [before p room e,show ¬h+10*m≤t by omega]
  have cert : ∀ j : Fin 17, ∀ c : Bool,
      (∀ k : Fin 8,Latched.read (Latched.answer c) (j.val+k.val)=(66:Nat).testBit k.val) ↔
      j.val=1 ∧ c=true := by decide +kernel
  rw [and_iff_right (show h+10*m≤t by omega),←cert ⟨(t-(h+10*m))%17,by omega⟩ b]
  unfold flash
  apply forall_congr'
  intro k
  rw [late p (by omega),Latched.read,Latched.read]
  dsimp only
  rw [show (t+k.val-(h+10*m))%17=((t-(h+10*m))%17+k.val)%17 by omega]

theorem signal {w : Branch.Program} {q : Bool} (v : valid q w) (t : Nat) :
    flash (seed w q) t ↔ finish (Branch.ticks w)≤t ∧
      (t-finish (Branch.ticks w))%17=1 ∧ output q w=true :=
  handoffSignal (reaches v) (by unfold hops handover;omega) t

theorem temporal {w : Branch.Program} {q : Bool} (v : valid q w) :
    seen (seed w q) ↔ output q w=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((signal v t).mp h).2.2
  exact fun h => ⟨finish (Branch.ticks w)+1,(signal v _).mpr ⟨by omega,by omega,h⟩⟩

namespace Block

theorem heard (n a b : Nat) (v : b≤a) :
    seen (input (word n a b)) ↔ a=b := by
  have h : Branch.valid false (program (word n a b)) :=
    ⟨(by change 0≤Branch.score _ _;rw [amount];omega),True.intro⟩
  exact ((temporal h).trans (detects h).symm).trans (equal n a b v)

theorem signalStates (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k)
    (done : Fin k → Bool)
    (ok : ∀ a b,a≤n → b≤a →
      (done ((patch n a b).foldl read start)=true ↔
        seen (input (word n a b)))) : n+1≤k :=
  states n k start read done fun a b u v =>
    ((ok a b u v).trans (heard n a b v)).trans (equal n a b v).symm

end Block
end Rule30.Quad.Glider.Lamp
