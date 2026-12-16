import Rule30.CompassQueueFlareSpoolRead

/-! One literal source bit is installed at a site determined by word length alone. The fixed periods and the signal's travel time give an exact first double zero at the first empty command. This is a promised family. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

def anchor (k : Nat) : Int := 26+286*↑k

def code : Encoding where
  left.bits := List.ofFn fun i : Fin 143 => bit (63-↑i.val)
  left.positive := by rw [List.length_ofFn];decide
  right.bits := List.ofFn fun i : Fin 143 => bit (65+↑i.val)
  right.positive := by rw [List.length_ofFn];decide
  start w := anchor w.length
  data w := [w.getLast?.getD true]

theorem layout (w : Word) (y : Int) : code.row w y=
    if y=anchor w.length then w.getLast?.getD true else bare y := by
  rw [Encoding.row]
  dsimp only [code]
  split
  · rw [if_neg (by omega)]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,bare]
    exact same (by unfold anchor at *;omega)
  split
  · rename_i l
    rw [List.length_cons,List.length_nil] at l
    have v : y=anchor w.length := by omega
    subst y;simp
  rename_i l
  rw [List.length_cons,List.length_nil] at l
  rw [if_neg (by omega)]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,bare,
    List.length_cons,List.length_nil]
  exact same (by unfold anchor at *;omega)

theorem length (n : Nat) : (writes n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [writes,List.length_cons,ih];omega

theorem literal (n : Nat) (b : Bool) (y : Int) :
    code.row (wordIn n b) y=if y=anchor (limit n) then !b else bare y := by
  rw [layout]
  have u : (wordIn n b).length=limit n := by
    simp only [wordIn,List.length_append,length,List.length_cons,List.length_nil,limit]
  have v : (wordIn n b).getLast?=some (!b) := by simp [wordIn]
  rw [u,v];rfl

theorem embedded (n : Nat) (b : Bool) :
    code.row (wordIn n b)=if b then yes (limit n) else bare := by
  have a := (Mill.Socket.independent bare (limit n) false false false).1
  rw [(Mill.Socket.ready _).opened.unchanged,
    show Mill.Socket.lhs (limit n) false=anchor (limit n) by
      unfold Mill.Socket.lhs Mill.Socket.off Mill.base anchor;simp;omega] at a
  cases b
  · funext y
    rw [literal,if_neg (by decide : ¬false=true)]
    split
    · subst y;rw [bare,same (j:=64) (by unfold anchor;omega)];decide
    rfl
  rw [if_pos rfl,yes,show true=(!false) by rfl,a]
  funext y
  rw [literal,Copy.flip]
  split
  · subst y;rw [bare,same (j:=64) (by unfold anchor;omega)];decide
  rfl

theorem intrinsic (n : Nat) (b : Bool) :
    (∃t,double (trace (code.row (wordIn n b)) 2) t) ↔ Halts CTS.next CTS.halted (initial n b) := by
  rw [embedded,halts]
  cases b
  · exact iff_of_false (fun ⟨t,e⟩ => (Mill.Socket.Quiet.absent Mill.Socket.neutral t) e) (by decide)
  exact iff_of_true ⟨_,(Drift.Scan.signal (limit n)).first.1⟩ rfl

theorem exactDate (n : Nat) :
    let f := run (code.row (wordIn n true))
    let j := 4*n+4
    First (fun i => CTS.halted (sample f n i)) j ∧
    First (double (line0 f)) (contact f j) ∧ contact f j=1194+1144*n := by
  dsimp only
  rw [embedded,show 4*n+4=2*limit n by unfold limit;omega]
  have v := sync n true
  exact ⟨v.stopped.1,v.stopped.2,v.at_empty.trans (by unfold date limit;omega)⟩

theorem forever (n j : Nat) :
    let f := run (code.row (wordIn n false))
    ¬CTS.halted (sample f n j) ∧ ¬double (line0 f) j := by
  dsimp only
  rw [embedded]
  exact (sync n false).running j

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool
