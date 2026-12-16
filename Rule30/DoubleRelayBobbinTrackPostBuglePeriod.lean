import Rule30.DoubleRelayBobbinTrackPostBugleLoop

/-! An ultimately periodic list of orders gives an ultimately
periodic western preparation. The two encodings use identical
tails and differ only at site 164. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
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
open HiddenTile.Birch (Exterior)

variable {p : Plan} {m n : Nat} {v : Bool}

theorem advance (p : Plan) (l : m<n) : time p m<time p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := increasing p n
    by_cases f : m=n
    · rw [f];omega
    have := ih (by omega)
    omega

theorem sameWest (p : Plan) (v : Bool) (n : Nat) (j : Int) (l : j<160) :
    run (init p v) (time p n) j=tape (rest p n) 0 (j-160) := by
  have g := (input p v n).1 (j-160) (by omega)
  rwa [view,show (160:Int)+(j-160)=j by omega] at g

theorem finitePlan (l : m<n) (e : rest p m=rest p n) (v : Bool) :
    finite (init p v) (time p n) := by
  have a := advance p l
  have h : finite (init p v) (time p m+(time p n-time p m)) := by
    apply returning (d:=0) (by omega) (by decide)
    intro j r
    rw [Nat.add_sub_of_le (by omega),Int.natCast_zero,Int.sub_zero,
      sameWest _ _ _ _ (by omega),sameWest _ _ _ _ (by omega),e]
  rwa [Nat.add_sub_of_le (by omega)] at h

def encoding (p : Plan) (a q : Nat) (u : 0<q) : Encoding where
  left := ⟨List.ofFn (fun i : Fin q => init p false (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact u⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn (fun i : Fin (a+165) => init p (w.headD false) (-↑a+↑i.val))

theorem unchanged (p : Plan) (v : Bool) (j : Int) (l : j<164) :
    init p false j=init p v j := by
  cases v
  · rfl
  exact Classical.byContradiction fun e => (show j≠164 by omega) ((one p j).mp e)

theorem encoded {a q : Nat} (u : 0<q) (w : List Bool) (e : Exterior (init p false) a q) :
    (encoding p a q u).row w=init p (w.headD false) := by
  funext j
  rw [Encoding.row]
  simp only [encoding,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  next l =>
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read u,show (-1:Int)-↑(a+(-↑a-j-1).toNat:Nat)=j by omega]
    exact unchanged _ _ _ (by omega)
  split
  next l =>
    rw [show (-(a:Int)+↑(j- -↑a).toNat)=j by omega]
  next l =>
    have f : 165≤j := by omega
    rw [init,view,Courier.initial,if_neg (by omega),if_neg (by omega)]
    simp [Period.read]

theorem common (l : m<n) (e : rest p m=rest p n) :
    ∃E : Encoding,∀w : List Bool,E.row w=init p (w.headD false) := by
  obtain ⟨a,q,u,_,f⟩ := finitePlan l e false
  exact ⟨encoding p a q u,fun w => encoded u w f⟩

theorem fixed (d : Order) :
    ∃E : Encoding,∀w : List Bool,E.row w=init (fun _=>d) (w.headD false) :=
  common (m:=0) (n:=1) (by decide) rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
