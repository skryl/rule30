import Rule30.TrackChimeFuseAlarm

namespace Rule30.TrackChime.Fuse
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! All input differences occur in the declared 16-site
windows. In particular the suffix contains no second encoding
of any symbol, check bit, total or position. -/

def faces (v : Word) := v.flatMap tile

theorem join_faces (v : Word) : blocks v=faces v ++ cap := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [blocks,ih,faces,faces,List.flatMap_cons,List.append_assoc]

theorem face_size (v : Word) : (faces v).length=548*v.length := by
  have t := block_size v
  rw [join_faces,List.length_append,cap_size] at t
  omega

theorem digit (v : Word) (i k : Nat) (l : i<v.length) (s : k<548) :
    (blocks v)[548*i+k]?=some (contact v[i] k) := by
  induction v generalizing i with
  | nil => contradiction
  | cons t v ih =>
    rw [blocks]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [tile_size];omega),
        tile,List.getElem?_ofFn,dif_pos s]
      rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [tile_size];omega),
        tile_size,show 548*i+548+k-548=548*i+k by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ l)

theorem grid (v : Word) (r i k : Nat) (h : fits v.length r)
    (l : i<v.length) (s : k<548) :
    install v r (77+548*↑i+↑k)=contact v[i] k := by
  rw [show (77:Int)+548*↑i+↑k=77+↑(548*i+k:Nat) by omega,expose _ _ h _
    (by rw [block_size];omega),digit _ _ _ l s]
  rfl

theorem local_change (v w : Word) (r i k : Nat) (h : fits v.length r)
    (z : w.length=v.length) (l : i<v.length) (s : k<548) :
    install v r (77+548*↑i+↑k)≠install w r (77+548*↑i+↑k) ↔
      v[i]≠w[i]'(by omega) ∧ k∈changed := by
  rw [grid _ _ _ _ h l s,grid _ _ _ _ (by rw [z];exact h) (by omega) s]
  have p : contact false k≠contact true k ↔ k∈changed := exact_sites ⟨k,s⟩
  have t : ∀a b : Bool, contact a k≠contact b k ↔ a≠b ∧ k∈changed := by
    intro a b
    cases a <;> cases b <;> simp [p]
    exact ne_comm.trans p
  exact t _ _

theorem tail (v : Word) (r : Nat) (h : fits v.length r) (i : Int)
    (l : 77+548*↑v.length≤i) :
    install v r i=
      ((cap ++ (spread (ender v.length r) ++ trailer))[(i-77-548*↑v.length).toNat]?).getD false := by
  let j := (i-77).toNat
  have q : i-73=↑(4+j:Nat) := by unfold j;omega
  rw [install,if_neg (by omega),q,literal _ _ h,
    List.getElem?_append_right (by change 4≤_;omega),show 4+j-lead.length=j by
      change 4+j-4=j;omega,input,join_faces,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by rw [face_size];unfold j;omega),face_size,
    show j-548*v.length=(i-77-548*↑v.length).toNat by unfold j;omega]

theorem outside (v w : Word) (r : Nat) (h : fits v.length r) (z : w.length=v.length)
    (i : Int) (l : i<77 ∨ 77+548*↑v.length≤i) : install v r i=install w r i := by
  have q : fits w.length r := by rw [z];exact h
  cases l with
  | inl a => rw [west _ _ h _ a,west _ _ q _ a]
  | inr a => rw [tail _ _ h _ a,tail _ _ q _ (by omega),z]

end Rule30.TrackChime.Fuse
