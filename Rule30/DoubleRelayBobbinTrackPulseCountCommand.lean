import Rule30.DoubleRelayBobbinTrackPulseCountEncoding

/-! Read a generated packet on its actual second pass, including the
rest of the queue and all earlier writes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def rank (u : List Pair) (q : Pair) (v : List Pair) :=
  (input (u++q::v)).length+(u.flatMap born).length

def rest (u v : List Pair) : Word :=
  (v.flatMap born ++ mark 15) ++ u.flatMap issued

def phase (a : Bool) : Fin program.size := ⟨9+2*a.toNat,by cases a <;> decide⟩

def pending (u : List Pair) (a : Bool) (v : List Pair) : Word :=
  zero (6-2*a.toNat) ++ zero 16 ++ rest u v

theorem atRank (u : List Pair) (q : Pair) (v : List Pair) :
    rank u q v=16*(u.length+v.length+2)+16*slots u := by
  rw [rank,(size _).1,(size u).2,List.length_append,List.length_cons]
  omega

theorem arrival (u : List Pair) (q : Pair) (v : List Pair) :
    after (input (u++q::v)) (rank u q v)=initial (born q ++ rest u v) := by
  rw [rank,after,Code.plus]
  change iterateSource CTS.next (after (input _) (input _).length) _=_
  rw [(send _).result,queue,List.flatMap_append,List.flatMap_cons,
    List.append_assoc,List.append_assoc]
  exact ((many second u).advance (born q ++ (v.flatMap born ++ mark 15))).trans
    (by rw [List.append_assoc];rfl)

theorem command (u : List Pair) (a : Bool) (v : List Pair) :
    after (input (u++(a,true)::v)) (rank u (a,true) v+(9+2*a.toNat))=
      ⟨phase a,true::pending u a v⟩ := by
  rw [after,Code.plus]
  change iterateSource CTS.next (after _ (rank _ _ _)) _=_
  rw [arrival]
  cases a <;> rfl

theorem appendant (u : List Pair) (a : Bool) (v : List Pair) :
    (after (input (u++(a,true)::v)) (rank u (a,true) v+(9+2*a.toNat)+1)).tape=
      pending u a v ++ issued (a,true) := by
  rw [after,Code.plus]
  change (iterateSource CTS.next (after _ (rank _ _ _+_)) 1).tape=_
  rw [command]
  change pending u a v ++ program.rules (phase a)=_
  have e : program.rules (phase a)=issued (a,true) := by cases a <;> decide +kernel
  rw [e]

theorem passed (u : List Pair) (q : Pair) (v : List Pair) :
    after (input (u++q::v)) (rank u q v+(born q).length)=
      initial (rest u v ++ issued q) := by
  rw [after,Code.plus]
  change iterateSource CTS.next (after _ (rank _ _ _)) _=_
  rw [arrival]
  exact (second q).advance _

theorem nextRank (u : List Pair) (q r : Pair) (v : List Pair) :
    rank (u++[q]) r v=rank u q (r::v)+(born q).length := by
  rw [rank,rank,List.append_assoc,List.singleton_append,List.flatMap_append,
    List.length_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.add_assoc]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
