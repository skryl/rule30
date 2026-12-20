import Rule30.BobbinLogicReturnComplexityQuantifier

/-! A QBF instance in one unmodified cyclic tag orbit. The third
binary symbol from the rear at a prescribed sweep is exactly the
truth value. No phase sequence is supplied to the running machine. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
open Action (act inv below)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (line Word)
set_option Elab.async false

def enter : Tape := [3,1,0,1,1,1,0,3,1,2,0,0,0,3,3,4,3]

def starter : Nat → Tape
  | 0 => []
  | n+1 => enter ++ (starter n).flatMap mirror

theorem launch (n : Nat) :
    Sends (zero (6*n)) (starter n) (address (floorBits n)) [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a : Sends (zero 6) enter (Memory.pulse false) [] := by
      apply Reel.sound
      decide +kernel
    have f := a.thenRun (Sends.empty (zero (6*n)))
    have g := (mirror_ok false (starter n)).thenRun ih
    rw [starter,show floorBits (n+1)=false::floorBits n by exact List.replicate_succ,
        address_cons,show zero (6*(n+1))=zero 6++zero (6*n) by
          rw [show 6*(n+1)=6+6*n by omega]
          exact List.replicate_append_replicate.symm]
    exact f.join g

def total (qs : List Bool) (d : Nat) := 7*qs.length+d

def machine (qs : List Bool) (e : Matrix) (d : Nat) :=
  starter qs.length ++ prepare qs e d ++ inv (total qs d+1) (starter qs.length)

theorem signal (qs : List Bool) (e : Matrix) (d : Nat) (l : e.height≤d) :
    Signal (zero (total qs d)) (machine qs e d) (bit (eval qs e.eval)) := by
  have s : Sends (zero (total qs d)) (starter qs.length)
      (path (floorBits qs.length) (d+qs.length)) [] := by
    rw [show zero (total qs d)=zero (6*qs.length)++zero (d+qs.length) by
      rw [show total qs d=6*qs.length+(d+qs.length) by unfold total;omega]
      exact List.replicate_append_replicate.symm]
    exact (launch qs.length).thenRun (Sends.empty _)
  intro p
  have f (r : Digit) := (s.thenRun (Sends.empty [r])).1
  rw [machine,Action.append,Action.append,f,prepare_ok qs e d l]
  exact undo (f _) (by simp [zero])

theorem marker (h : Nat) (d : Digit) :
    Sends (zero h++[d]) [0] (zero h++[d]) [d] := by
  have a : Sends (zero h) [0] (zero h) [0] := by
    induction h with
    | zero => exact ⟨rfl,rfl⟩
    | succ h ih =>
      rw [show zero (h+1)=[0]++zero h by exact List.replicate_succ]
      exact (Sends.row (v:=[0]) rfl).thenRun ih
  exact a.thenRun (Sends.row (by decide +revert))

theorem witness {h : Nat} {w : Tape} {d : Digit} (g : Signal (zero h) w d) :
    ∃ u, turns ⟨0,w++[0]⟩ (h+1) = ⟨d,u++[d]⟩ := by
  let s := zero h++[0]
  have a : Sends s w (zero h++[d]) (below w s) := by
    have x := g 0
    rw [(show ∀d : Digit,0+d=d by decide) d] at x
    exact ⟨x,rfl⟩
  have b := a.join (marker h d)
  have l : 0::act (w++[0]) s=s++[d] := by
    rw [b.1]
    have f : (0 : Digit)::zero h=zero h++[0] := by
      rw [show (0 : Digit)::zero h=zero (h+1) from List.replicate_succ.symm]
      exact List.replicate_append_replicate.symm
    rw [←List.cons_append,f]
  have e := Scale.closes l
  rw [b.2,show s.length=h+1 by simp [s,zero]] at e
  exact ⟨_,e⟩

def tape (qs : List Bool) (e : Matrix) (d : Nat) : Word :=
  Energy.literal 0 (machine qs e d ++ [0])

def sweepWord (w : Word) (t : Nat) := line source w (stamp w t)

theorem binary (qs : List Bool) (e : Matrix) (d : Nat) (l : e.height≤d) :
    ∃ u, sweepWord (tape qs e d) (total qs d+2) =
      u ++ birth (bit (eval qs e.eval)) := by
  obtain ⟨u,g⟩ := witness (signal qs e d l)
  refine ⟨children u,?_⟩
  rw [sweepWord,stamp,produced,Fifo.exact,tape,Energy.install,g]
  change children (u++[_])=_
  rw [children,List.flatMap_append,List.flatMap_singleton];rfl

def third (w : Word) := w.reverse[2]?

theorem result (qs : List Bool) (e : Matrix) (d : Nat) (l : e.height≤d) :
    third (sweepWord (tape qs e d) (7*qs.length+d+2)) = some (eval qs e.eval) := by
  obtain ⟨u,g⟩ := binary qs e d l
  rw [total] at g
  rw [g,third,List.reverse_append]
  cases eval qs e.eval <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
