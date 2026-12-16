import Rule30.QueueDialSealShift
import Rule30.WatchHeadCanalEdge

/-! A fixed pair of periodic exteriors and a backward-only synthesis whenever the delay contains an integral number of moving-clock periods. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096


def encode (f : Word → Layout) : Encoding where
  left := Flare.Rounds.left
  right := ⟨[false],by decide⟩
  start _ := 9
  data u := List.ofFn fun i : Fin ((f u).bound-9).toNat => (f u).board (9+↑i.val)

theorem encoded (f : Word → Layout) (u : Word) : (encode f).row u=(f u).board := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · rename_i h
    rw [(f u).west i h]
    simp only [Flare.Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (9:Int)+↑(i-9).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [(f u).upper _ (by omega)]
  simp [Period.read]

namespace Layout
variable (q : Layout)

def target : Row := fun z =>
  if z<q.d then q.mask z else ((raw q.p++q.w)[(z-q.d).toNat]?).getD false

def limit := q.d+↑(width q.p q.w)
def rewind := Flare.Back.prepare q.target q.limit q.delay

theorem blank (z : Int) (h : q.limit≤z) : q.target z=false := by
  unfold limit width at h
  rw [target,if_neg (by omega),List.getElem?_eq_none (by rw [List.length_append];omega)];rfl

theorem returns (h : period q.p q.w∣q.delay) : q.stage=q.target := by
  funext i
  by_cases l : i<q.d
  · rw [q.stageEq _ l,target,if_pos l]
  have p : q.origin≤i-↑q.delay := by unfold origin;omega
  obtain ⟨a,f⟩ := h
  have z := q.runner.fixed a (i-↑q.delay) p
  change frame q.board (period q.p q.w*a) _=q.board _ at z
  rw [←f,q.literal _ p,rail,show i-↑q.delay-q.origin=i-q.d by unfold origin;omega,
    frame,Int.sub_add_cancel] at z
  rw [target,if_neg l]
  exact z

theorem inverse (h : period q.p q.w∣q.delay) : q.rewind=q.board := by
  obtain ⟨z,a⟩ := Flare.Back.earlier q.blank q.delay
  exact Tower.Sentry.Canal.Edge.unique (t:=q.delay) ⟨q.limit-↑q.delay,a⟩
    ⟨q.bound,fun i v => q.upper _ (Int.le_of_lt v)⟩ (z.trans (q.returns h).symm)

end Layout

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
