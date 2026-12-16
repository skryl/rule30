import Rule30.TrackChimeAnswerPlace

namespace Rule30.TrackChime.Answer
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
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! Every gate runs in parallel, including the ones hidden
behind an earlier transmitting block. Each input pin occupies only
one physical cell and all remaining sites are shared. -/

def faces (v : Stream) := v.flatMap tile

theorem join_faces (v : Stream) : blocks v=faces v ++ cap := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [blocks,ih,faces,faces,List.flatMap_cons,List.append_assoc]

theorem face_size (v : Stream) : (faces v).length=548*v.length := by
  have t := block_size v
  rw [join_faces,List.length_append,Pulse137.cap_size] at t
  omega

theorem digit (v : Stream) (i k : Nat) (l : i<v.length) (s : k<548) :
    (blocks v)[548*i+k]?=some (cell v[i] k) := by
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

theorem grid (v : Stream) (r i k : Nat) (h : fits v.length r)
    (l : i<v.length) (s : k<548) :
    install v r (28+548*↑i+↑k)=cell v[i] k := by
  rw [show (28:Int)+548*↑i+↑k=28+↑(548*i+k:Nat) by omega,expose _ _ h _
    (by rw [block_size];omega),digit _ _ _ l s]
  rfl

theorem tail (v : Stream) (r : Nat) (h : fits v.length r) (i : Int)
    (l : 28+548*↑v.length≤i) :
    install v r i=
      ((cap ++ (spread (ender v.length r) ++ trailer))[(i-28-548*↑v.length).toNat]?).getD false := by
  let j := (i-28).toNat
  have q : i-24=↑(4+j:Nat) := by unfold j;omega
  rw [install,if_neg (by omega),q,literal _ _ h,
    List.getElem?_append_right (by change 4≤_;omega),show 4+j-headBits.length=j by
      change 4+j-4=j;omega,input,join_faces,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by rw [face_size];unfold j;omega),face_size,
    show j-548*v.length=(i-28-548*↑v.length).toNat by unfold j;omega]

theorem outside (v w : Stream) (r : Nat) (h : fits v.length r) (z : w.length=v.length)
    (i : Int) (l : i<28 ∨ 28+548*↑v.length≤i) : install v r i=install w r i := by
  have q : fits w.length r := by rw [z];exact h
  cases l with
  | inl a => rw [west _ _ h _ a,west _ _ q _ a]
  | inr a => rw [tail _ _ h _ a,tail _ _ q _ (by omega),z]



def baseSite (i : Nat) : Int := 28+548*↑i

theorem pins (v : Stream) (r i : Nat) (h : fits v.length r) (l : i<v.length) :
    install v r (194+548*↑i)=(v[i]).1 ∧ install v r (198+548*↑i)= !(v[i]).2 := by
  rw [show (194:Int)+548*↑i=28+548*↑i+↑(166:Nat) by omega,
    show (198:Int)+548*↑i=28+548*↑i+↑(170:Nat) by omega,
    grid _ _ _ _ h l (by decide),grid _ _ _ _ h l (by decide)]
  exact ⟨rfl,rfl⟩

theorem only (v w : Stream) (r : Nat) (h : fits v.length r)
    (z : w.length=v.length) (i : Int) (g : install v r i≠install w r i) :
    ∃k : Nat,∃l : k<v.length,
      (i=194+548*↑k ∧ (v[k]).1≠(w[k]'(by omega)).1) ∨
      (i=198+548*↑k ∧ (v[k]).2≠(w[k]'(by omega)).2) := by
  have q : ¬(i<28 ∨ 28+548*↑v.length≤i) := fun a => g (outside _ _ _ h z i a)
  let n := (i-28).toNat
  have l : n/548<v.length := by unfold n;omega
  have t : n%548<548 := by omega
  rw [show i=(28:Int)+548*↑(n/548:Nat)+↑(n%548:Nat) by unfold n;omega,
    grid v r _ _ h l t, grid w r _ _ (by rw [z];exact h) (by omega) t,cell,cell] at g
  refine ⟨_,l,?_⟩
  by_cases a : n%548=166
  · rw [if_pos a,if_pos a] at g
    exact Or.inl ⟨by unfold n at *;omega,g⟩
  rw [if_neg a,if_neg a] at g
  by_cases b : n%548=170
  · rw [if_pos b,if_pos b] at g
    exact Or.inr ⟨by unfold n at *;omega,fun e => g (congrArg Bool.not e)⟩
  rw [if_neg b,if_neg b] at g
  exact False.elim (g rfl)

theorem allGates (v : Stream) (r i : Nat) (h : fits v.length r) (l : i<v.length) :
    run (install v r) 7 (196+548*↑i)=andBit v[i] := by
  have y : Packet.Has (install v r) (baseSite i) 280 (source v[i]) := by
    intro k a
    rw [baseSite,grid _ _ _ _ h l (by omega)]
    exact (by decide +kernel : ∀a b : Bool,∀k : Fin 280,
      (source (a,b)).testBit k.val=cell (a,b) k.val) v[i].1 v[i].2 ⟨k,a⟩
  have q := y.after (m:=266) 7 (by decide) 161 (by decide)
  rw [show baseSite i+↑(7:Nat)+↑(161:Nat)=196+548*↑i by unfold baseSite;omega] at q
  exact q.symm.trans ((by decide +kernel : ∀a b : Bool,
    (Packet.evolve (source (a,b)) 7).testBit 161=andBit (a,b)) v[i].1 v[i].2)

end Rule30.TrackChime.Answer
