import Rule30.DoubleRelayBobbinTrackOriginStart

/-! The entire input-dependent part of the raw installation is the position of one finite header patch. All reads in the normal Queue coordinates become explicit physical reads after the unique stationary release. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "T" => Queue.stamp p w

def header := List.ofFn fun i : Fin ((Queue.data p).length+2) => core p i.val

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := ↑(Queue.stamp p w)
  data _ := header p

theorem blank : (code p).left.bits=[false] ∧ (code p).right.bits=[false] := ⟨rfl,rfl⟩

theorem extent : ((code p).data w).length=(Queue.data p).length+2 := List.length_ofFn

theorem encoded : (code p).row w=seed p w := by
  funext i
  rw [Encoding.row]
  change (if i<↑T then Watched.code.right.read (↑T-i-1).toNat else
    let k := (i-↑T).toNat
    if h : k<(header p).length then (header p).get ⟨k,h⟩
    else Watched.code.right.read (k-(header p).length))=core p (i-↑T)
  split
  · rename_i h
    rw [(left p).2 _ (by omega)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [header,List.get_eq_getElem,List.getElem_ofFn]
    rw [show ((i-↑T).toNat:Int)=i-↑T by omega]
  rename_i h
  simp only [header,List.length_ofFn] at h
  have e : Queue.stop p<i-↑T := by unfold Queue.stop;omega
  rw [(right p).2 _ e]
  simp [Watched.code,Period.read]

def station (x : Row) (t : Nat) : Row :=
  fun i => run x t (i+2*↑t)

theorem position (t : Nat) (e : pulse ((code p).row w) t=true) :
    station ((code p).row w) t=(Queue.code p).row w := by
  rw [encoded] at e ⊢
  rw [(start ..).mp e]
  funext i
  change ready p w (i+2*↑T)=_
  rw [placed,place,Int.add_sub_cancel]

theorem transport {t : Nat} (e : pulse ((code p).row w) t=true) (s : Nat) (i : Int) :
    run ((code p).row w) (t+s) (i+2*↑t)=run ((Queue.code p).row w) s i := by
  rw [encoded] at e ⊢
  rw [(start ..).mp e,run_add]
  exact raw ..

theorem gated (f : Row → Prop) :
    (∃t,pulse ((code p).row w) t=true ∧ f (station ((code p).row w) t)) ↔
      f ((Queue.code p).row w) := by
  constructor
  · rintro ⟨t,e,h⟩
    rwa [position p w t e] at h
  intro h
  have g : pulse ((code p).row w) T=true := by rw [encoded,start]
  exact ⟨_,g,by rw [position p w _ g];exact h⟩

end Rule30.DoubleRelay.Bobbin.Track.Origin
