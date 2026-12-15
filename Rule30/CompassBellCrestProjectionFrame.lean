import Rule30.CompassBellCrestProjectionDigit

/-!
Before the first report, each cell in the padded frame can be
computed separately by a path of table lookups. No intermediate
frame, phase counter over a queue, or prior command is required.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
open Pulse (Word)
open Plan (Target Slot)
open Aligned (Fits Before frame after residue originPhase)

def tagged (p : Target) (s : p.Frame) := paint p s.q s.cells

def phase (p : Target) (n d : Nat) :=
  if d=0 then originPhase p else residue p n

def recover (p : Target) (w : Word) (d : Nat) : p.Frame :=
  ⟨phase p w.length d, List.ofFn fun i : Fin (Padded.span p w d) =>
    strip p (path p w d i.val)⟩

variable {p : Target} {w : Word} {d : Nat}

theorem nextPhase (a : Fits p) (h : Before p (p.start w) d) :
    after p (frame p (p.start w) d)=residue p w.length := by
  induction d with
  | zero =>
    change after p (p.start w)=_
    rw [Aligned.sourcePhase]
    simp [Target.start,Plan.erase_pack,residue,originPhase]
  | succ d ih =>
    rw [Aligned.more,(Aligned.advance p a _ (h d (by omega))).2]
    exact ih (fun i l => h i (by omega))

theorem startPhase (a : Fits p) (h : Before p (p.start w) d) :
    (frame p (p.start w) d).q=phase p w.length d := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [Aligned.more,phase,if_neg (by omega)]
    exact nextPhase a (d:=d) (fun i l => h i (by omega))

theorem node (a : Fits p) (h : Before p (p.start w) d) (i : Nat) :
    (tagged p (frame p (p.start w) d))[i]?.getD none=path p w d i := by
  induction d generalizing i with
  | zero => exact start p w i
  | succ d ih =>
    have e : Before p (p.start w) d := fun j l => h j (by omega)
    let s := frame p (p.start w) d
    have g : tagged p (p.advance s)=(tagged p s).flatMap (children p (residue p w.length)) := by
      have b : (p.advance s).q=residue p w.length := nextPhase a e
      rw [tagged,b]
      exact independent p a _ _ _ (h d (by omega))
    rw [Aligned.more,g,lookup,path]
    exact congrArg (fun t => digit p _ t _) (ih e _)

theorem lookupCell (a : Fits p) (h : Before p (p.start w) d) (i : Nat) :
    (frame p (p.start w) d).cells[i]?.getD none=strip p (path p w d i) := by
  rw [←node a h i]
  let s := frame p (p.start w) d
  have g : s.cells[i]?=(tagged p s)[i]?.map (strip p) := by
    rw [←List.getElem?_map,tagged,erased]
  change s.cells[i]?.getD none=strip p ((tagged p s)[i]?.getD none)
  rw [g]
  cases (tagged p s)[i]? <;> rfl

theorem recovered (a : Fits p) (h : Before p (p.start w) d) :
    recover p w d=frame p (p.start w) d := by
  have q := startPhase a h
  have u : (recover p w d).cells=(frame p (p.start w) d).cells := by
    apply List.ext_getElem (by simp only [recover,List.length_ofFn,Padded.width])
    intro i _ l
    have g := lookupCell a h i
    rw [List.getElem?_eq_getElem l] at g
    simp only [recover,List.getElem_ofFn]
    exact g.symm
  change Target.Frame.mk (phase p w.length d) (recover p w d).cells=_
  rw [←q,u]

theorem single {v : Word} (l : w.length=v.length) (i : Nat)
    (e : w[i/p.width^d]?=v[i/p.width^d]?) : path p w d i=path p v d i := by
  induction d generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one] at e
    rw [path,path,root,root,e]
  | succ d ih =>
    rw [path,path,l,ih (i/p.width)]
    rwa [Nat.div_div_eq_div_mul,←Nat.pow_succ']

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
