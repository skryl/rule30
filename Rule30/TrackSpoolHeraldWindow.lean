import Rule30.TrackSpoolHeraldFront

/-!
An early fixed 19-bit pattern on the *source*. This witnesses
halt before draining the high turn. Only three positions of the
window are high, at offsets 0, 11 and 18.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
set_option Elab.async false
set_option maxHeartbeats 270000

def signalWord : Word :=
  [true,false,false,false,false,false,false,false,false,false,
    false,true,false,false,false,false,false,false,true]

def Sees {p : CTS.Program} (x : CTS.Config p) :=
  x.phase.val=2 ∧ ∃v,x.tape=signalWord++v

def WindowAt {p : CTS.Program} (x : CTS.Config p) (t : Nat) :=
  Sees (iterateSource CTS.next x t)

theorem seesHit (c : Weave.Table) {x : CTS.Config (Weave.program c)} (s : Mode)
    (h : Sees x) : watch s x 19=hit := by
  obtain ⟨i,w⟩ := x
  change i.val=2 ∧ ∃v,w=signalWord++v at h
  obtain ⟨p,v,rfl⟩ := h
  have e : i=(2:Fin 8) := Fin.ext p
  rw [e,show 19=signalWord.length from rfl,opening]
  cases s <;> simp [scan,signalWord,Weave.program,Code.shift,tick] <;> decide +kernel

theorem reports (c : Weave.Table) {x : CTS.Config (Weave.program c)} (s : Mode)
    {t : Nat} (h : WindowAt x t) : Rings s x :=
  (shift _ _ t).mpr ⟨19,seesHit c _ h⟩

def lowLine (P u : Word) := Weave.middle (Weave.stream (Track.machine P).compile (false,u))

theorem lowLength (P u : Word) : (lowLine P u).length=12*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have e : lowLine P (b::u)=Weave.record (some b)++Weave.record none++lowLine P u := by
      cases b <;> rfl
    rw [e,List.length_append,ih,List.length_cons,
      show (Weave.record (some b)++Weave.record none).length=12 by cases b <;> rfl]
    omega

theorem lowJoin (P u v : Word) : lowLine P (u++v)=lowLine P u++lowLine P v := by
  change Weave.middle ((u++v).flatMap ((Track.machine P).compile.write false))=_
  rw [List.flatMap_append,Weave.middle,List.flatMap_append]
  rfl

theorem lowOut (P u : Word) :
    Code.emit (p:=Weave.program (Track.machine P).compile) (Weave.slot false) (lowLine P u)=
      Weave.input (thin u) := by
  have f := (Weave.scanned (Track.machine P).compile false
    (Weave.stream (Track.machine P).compile (false,u))).2
  have e := Weave.Machine.exactly (Track.machine P) (false,u)
  rw [halve] at e
  exact f.trans (congrArg (fun z => Weave.input z.2) e)

theorem lowCut (P r : Word) (k : Nat) (l : r.length=4*k) :
    iterateSource CTS.next
      (Weave.pivot (Track.machine P).compile false
        (Weave.stream (Track.machine P).compile (false,r++[false]))) (12*(4*k))=
      (⟨Weave.slot false,lowLine P [false]++Weave.input (thin r)⟩ :
        CTS.Config (Weave.program (Track.machine P).compile)) := by
  have p := Code.passBy (p:=Weave.program (Track.machine P).compile)
    (Weave.slot false) (lowLine P r) (lowLine P [false])
  rw [←lowJoin,lowLength,lowOut,l,show 12*(4*k)=8*(6*k) by omega,Weave.fixed] at p
  rw [show 12*(4*k)=8*(6*k) by omega]
  exact p

theorem early (P r v : Word) (k : Nat) (l : r.length=4*k) (a : thin r=true::false::v) :
    let x := iterateSource CTS.next (cfg P false (r++[false]))
      (8*(r++[false]).length+12*(4*k)+2)
    Sees x ∧ x.tape.length=10+16*k := by
  have d := thin_length r
  rw [a,List.length_cons,List.length_cons,l] at d
  have f := Weave.middleAt (Track.machine P).compile (false,r++[false])
  change iterateSource CTS.next (cfg P false (r++[false])) (8*(r++[false]).length)=_ at f
  dsimp only
  rw [Code.plus,Code.plus,f,lowCut _ _ k l,a]
  change Sees (p:=Weave.program (Track.machine P).compile)
    ⟨(2:Fin 8),signalWord++(List.replicate 7 false++Weave.input v)⟩ ∧
    (signalWord++(List.replicate 7 false++Weave.input v)).length=10+16*k
  refine ⟨⟨rfl,_,rfl⟩,?_⟩
  rw [List.length_append,List.length_append,List.length_replicate,Weave.length,
    show signalWord.length=19 from rfl]
  omega

end Rule30.TrackSpool.Herald
