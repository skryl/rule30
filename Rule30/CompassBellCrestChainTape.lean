import Rule30.CompassBellCrestChainOrbit

/-!
Count the actual queue symbols, excluding every padding gap from the
frame representation. The silent branch doubles at every generation.
The marked branch has an additional block after the initial pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Pulse (Word)
open Plan (Target Slot erase pack)
open Aligned (roots colours)

variable (p : Target)

private theorem eraseMore (u : Word) (v : List Slot) :
    erase (pack p.width u++v)=u++erase v := by
  rw [erase,List.filterMap_append]
  exact congrArg (fun w => w++erase v) (Plan.erase_pack p.width u)

theorem written (q : p.Phase) (u : List Slot) :
    erase (p.scan q u).cells=(colours p q (erase u)).flatMap p.prog.rules := by
  induction u generalizing q with
  | nil => rfl
  | cons z u ih =>
    cases z with
    | none =>
      dsimp only [Target.scan]
      rw [eraseMore,List.nil_append]
      exact ih q
    | some b =>
      change erase (pack p.width (p.emit q b)++(p.scan (p.inc q) u).cells)=
        (colours p q (b::erase u)).flatMap p.prog.rules
      rw [eraseMore,ih]
      cases b <;> rfl

theorem output (s : p.Frame) :
    (p.source (p.advance s)).tape=(roots p s).flatMap p.prog.rules :=
  written p _ _

def blocks (d : Nat) : Nat → Word
  | 0 => []
  | n+1 => base d++blocks d n

theorem count (d n : Nat) : (blocks d n).length=n*(d+2) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks,List.length_append,basic,ih,Nat.succ_mul,Nat.add_comm]

theorem emitted (d n : Nat) :
    (List.replicate n (zero d)).flatMap (table d).prog.rules=blocks d (n*2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih,Nat.succ_mul,blocks,blocks,
      show (table d).prog.rules (zero d)=base d++base d by rfl,List.append_assoc]

def queue (d : Nat) (b : Bool) (k : Nat) := (table d).source (stage d b k)

theorem nextTape (d : Nat) (b : Bool) (k : Nat) (h : k<d ∨ b=false) :
    (queue d b (k+1)).tape=
      blocks d (2^(k+1))++(if b then unit (d+2) (k+2) else []) := by
  have e := (orbit d b k (h.imp_left (fun u => by omega))).1
  change ((table d).source (Aligned.frame (table d) (input d b) (k+1))).tape=_
  rw [Aligned.more,output]
  change (roots (table d) (stage d b k)).flatMap (table d).prog.rules=_
  rw [e,expected,List.flatMap_append,emitted,Nat.pow_succ]
  cases b with
  | false => rfl
  | true =>
    have q : k<d := h.resolve_right (by decide)
    rw [traveler,if_pos rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos rfl]
    change _++rule d (min (k+1) (d+1))=_
    rw [rule,if_neg (by omega),if_neg (by omega),Nat.min_eq_left (by omega)]

theorem initialQueue (d : Nat) (b : Bool) :
    queue d b 0=CTS.initial (table d).prog (seed d b) := (table d).source_start _

theorem silentTape (d k : Nat) : (queue d false k).tape=blocks d (2^k) := by
  cases k with
  | zero =>
    rw [initialQueue]
    change seed d false=blocks d 1
    rw [blocks,blocks,List.append_nil,base,unit]
    simp [seed,show d+2-0-1=d+1 by omega,List.replicate_succ]
  | succ k => rw [nextTape d false k (.inr rfl),if_neg (by decide),List.append_nil]

theorem doubling (d k : Nat) : (queue d false k).tape.length=2^k*(d+2) := by
  rw [silentTape,count]

theorem liveCount (d k : Nat) (h : k<d) :
    (queue d true (k+1)).tape.length=(2^(k+1)+1)*(d+2) := by
  rw [nextTape d true k (.inl h),if_pos rfl,List.length_append,count,full _ _ (by omega),Nat.succ_mul]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
