import Rule30.CopperGuardPierBell

/-!
The arming test and heartbeat comparison use a finite history at
one fixed site. Equivalently, the entire detector is a fixed Boolean
predicate on one finite block of a row. The block is large because
its width depends on the raw program header, fixed for Track.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

variable (p : Program)

abbrev Block := Fin (2*span p+1) → Bool
def strip (x : Row) : Block p := fun i => x (↑i.val-↑(span p))
def extend (b : Block p) : Row := fun k =>
  if h : (k+↑(span p)).toNat<2*span p+1 then b ⟨_,h⟩ else false

def alert (b : Block p) : Bool :=
  ((List.range 11).any (fun k => run (extend p b) k 0)) &&
  decide (run (extend p b) (span p) 0≠run (extend p b) (span p-11) 0)

theorem visible (x : Row) (t : Nat) (l : t≤span p) :
    run (extend p (strip p x)) t 0=run x t 0 := by
  apply light_cone
  intro i a b
  rw [extend,dif_pos (by omega),strip]
  congr 1
  change ↑(i+↑(span p)).toNat-↑(span p)=i
  omega

theorem fires (x : Row) (t : Nat) :
    alert p (strip p (run x t))=true ↔ Alarm p x (t+span p) := by
  have z : 11≤span p := by unfold span;omega
  have e (k : Nat) (l : k≤span p) :
      run (extend p (strip p (run x t))) k 0=run x (t+k) 0 := by
    rw [visible _ _ _ l,run_add]
  simp only [alert,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq,
    e _ (Nat.le_refl _),e _ (Nat.sub_le _ _),Alarm,Nat.le_add_left,true_and,
    Nat.add_sub_cancel,show t+span p-11=t+(span p-11) by omega]
  exact and_congr_left' (exists_congr fun k => and_congr_right fun h => by rw [e _ (by omega)])

theorem continuously (x : Row) :
    (∃t,alert p (strip p (run x t))=true) ↔ Sounds p x := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(fires _ _ _).mp h⟩
  rintro ⟨t,h⟩
  exact ⟨t-span p,(fires _ _ _).mpr (by rwa [Nat.sub_add_cancel h.1])⟩

end Rule30.Copper.GuardPier
