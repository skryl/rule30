import Rule30.TrackPrismTime

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

variable {P : CTS.Program} {u : Word} {s : Cursor P} {c : CTS.Config P} {t q : Nat}

/-- An external appointment ends at the second raw cell of the first
command whose second reading is high. -/
inductive Report (u : Word) : Cursor P → (Nat × Int) → Prop
  | here (s) (f : done u s=true) : Report u s (last u s)
  | next (s) {z} (g : done u s=false) (x : Report u (advance u s) z) : Report u s z

def Stop (u : Word) (P : CTS.Program) := Report u (start u P)

theorem unique {z w : Nat × Int} (x : Report u s z) (y : Report u s w) : z=w := by
  induction x generalizing w with
  | here s f =>
    cases y with
    | here => rfl
    | next _ g _ => rw [g] at f;contradiction
  | next s g _ ih =>
    cases y with
    | here _ f => rw [g] at f;contradiction
    | next _ _ m => exact ih m

theorem high {z : Nat × Int} (x : Report u s z) : run (input u) z.1 z.2=true := by
  induction x with
  | here s f => exact f
  | next _ _ _ ih => exact ih

theorem verify {z : Nat × Int} (x : Report u s z) (g : aligned s c) :
    Halts CTS.next CTS.halted c := by
  induction x generalizing c with
  | here s f => exact ⟨0,(empty g).mp f⟩
  | next s l _ ih =>
    obtain ⟨n,w⟩ := ih (transfer g l)
    exact ⟨n+1,w⟩

theorem complete (g : aligned s c) (x : Halts CTS.next CTS.halted c) :
    ∃z,Report u s z := by
  obtain ⟨n,w⟩ := x
  induction n generalizing s c with
  | zero => exact ⟨_,.here s ((empty g).mpr w)⟩
  | succ n ih =>
    cases f : done u s with
    | true => exact ⟨_,.here s f⟩
    | false =>
      obtain ⟨_,m⟩ := ih (transfer g f) w
      exact ⟨_,.next s f m⟩

theorem detector (u : Word) (P : CTS.Program) :
    (∃z,Stop u P z) ↔ Halts CTS.next CTS.halted (CTS.initial P u) :=
  ⟨fun ⟨_,w⟩ => verify w (init ..),complete (init ..)⟩

def Rejects (u : Word) (s : Cursor P) :=
  ∀d,depth u (s.front+2)≤d → ¬OpenTo u (probe s.front s.age) d

def visit (u : Word) : Nat → Cursor P → Cursor P
  | 0,s => s
  | n+1,s => visit u n (advance u s)

theorem forever (g : aligned s c) (l : ¬Halts CTS.next CTS.halted c) (k : Nat) :
    done u (visit u k s)=false ∧ Rejects u (visit u k s) := by
  induction k generalizing s c with
  | zero =>
    have e : done u s=false :=
      Bool.eq_false_iff.mpr (fun y => l ⟨0,(empty g).mp y⟩)
    refine ⟨e,fun d p => sealed p (fun z => ?_)⟩
    rw [(admitted g).mpr z] at e;contradiction
  | succ k ih =>
    have e : done u s=false :=
      Bool.eq_false_iff.mpr (fun y => l ⟨0,(empty g).mp y⟩)
    exact ih (transfer g e) (fun ⟨n,w⟩ => l ⟨n+1,w⟩)

end Rule30.TrackPrism
