import Rule30.DoubleRelayBobbinTrackPostBugleFlightInput

/-! A common finite installation for all four gate values, for
each chosen transport distance. The detector is independent of it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)
open HiddenTile.Birch (Exterior)

def permit (w : List Bool) := w.headD false
def value (w : List Bool) := w.tail.headD false

def encoding (k a q : Nat) (u : 0<q) : Encoding where
  left := ⟨List.ofFn (fun i : Fin q => initial k false false (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact u⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn (fun i : Fin (a+165+k) =>
    initial k (permit w) (value w) (-↑a+↑i.val))

variable {k a q : Nat}

theorem encoded (u : 0<q) (w : List Bool) (e : Exterior (initial k false false) a q) :
    (encoding k a q u).row w=initial k (permit w) (value w) := by
  funext j
  rw [Encoding.row]
  simp only [encoding,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  next l =>
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read u,show (-1:Int)-↑(a+(-↑a-j-1).toNat:Nat)=j by omega]
    rw [initial,initial,board,board,if_pos (by omega),if_pos (by omega)]
  split
  next l =>
    rw [show (-(a:Int)+↑(j- -↑a).toNat)=j by omega]
  next l =>
    have f : 165+(k:Int)≤j := by omega
    rw [initial,board,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    simp [Period.read]

theorem install (l : 0<k) :
    ∃E : Encoding,∀w : List Bool,E.row w=initial k (permit w) (value w) := by
  obtain ⟨a,q,u,_,f⟩ := bounded (ready k false false (fun _=>false)) l
  exact ⟨encoding k a q u,fun w => encoded u w f⟩

theorem complete (l : 0<k) :
    ∃E : Encoding,∀w : List Bool,∀dense t,
      report dense (E.row w) t ↔
        (permit w && value w)=true ∧ ∃n,t=64360*k+138628*n+482 := by
  obtain ⟨E,q⟩ := install l
  refine ⟨E,fun w dense t => ?_⟩
  rw [q]
  exact activation l _ _ _ _ _

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
