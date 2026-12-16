import Rule30.CouplerFreshPin

/-! An arbitrarily distant independent input site despite an
unrestricted eastern continuation. The same Triple executes every
one of the requested KEEP pairs before the input is sampled. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

variable {α β γ δ : Bool} {o l : Nat}

variable {op : Op} {D : Data}

theorem arbitrary (h : Active x D) (w k : Nat) :
    ∃y J t v,Active y D ∧ 50+26*k+w≤J ∧ J<26*k+t ∧
      t≤horizon (-1) (2^(50+26*k+w)) ∧ Pin y J k t v := by
  let N := 50+26*k+w
  obtain ⟨r,s,_,_,g,l,f,_⟩ := choice h 0 N
  obtain ⟨t,b,a⟩ := eventually h (show r+k<s+k by omega)
  have top : t≤horizon (-1) (2^N) := by
    have q := Archive.capped (show 2*(s+k-(r+k))≤2*2^N by omega)
    unfold horizon advanceBy at *
    omega
  have o : Open (atAge x r) N k t N := by
    refine ⟨atAge x r,atAge x s,t,fun _ _=>rfl,f,by omega,?_⟩
    have e (n : Nat) : sense (atAge x n) k t=run (atAge x (n+k)) t (-1) := by
      rw [sense,atAge,atAge,atAge,Echo.compose,show 2*n+2*k=2*(n+k) by omega]
    rw [e,e]
    exact a.2
  obtain ⟨j,d,n,z⟩ := o.last
  obtain ⟨y,u,v,r',m,y',e⟩ := essential n z d (by unfold N;omega)
  exact ⟨y,j,u,v,r'.active (by unfold N;omega) (kept h r),d,m,Nat.le_trans y' top,e⟩

def feeder (x p : Row) (k : Nat) :=
  fit x (mount p (atAge x k)) (52*k) (26*k)

theorem rewind (x p : Row) (k : Nat) :
    atAge (feeder x p k) k=mount p (atAge x k) ∧ Near (feeder x p k) x (78*k) := by
  have v : Near (mount p (atAge x k)) (aim x (52*k) (26*k)) 0 := by
    rw [←hold]
    exact fun _ l=>if_neg (by omega)
  have f := aimed v
  rw [hold]
  exact ⟨f.1,fun _ l=>f.2 _ (by omega)⟩

theorem prep (a : Before z (feeder x p k) w) (r : 26*k≤w) :
    Before (mount x z) x w ∧ Near z (mount x z) (78*k) ∧
    atAge z k=mount p (atAge (mount x z) k) := by
  have h := rewind x p k
  have e : Near z (mount x z) (78*k) := by
    intro j l
    rw [mount]
    split
    · rw [a _ (by omega),h.2 j l]
    rfl
  refine ⟨?_,e,?_⟩
  · intro j l
    rw [mount]
    split
    · rfl
    rw [a _ l,h.2 _ (by omega)]
  funext j
  by_cases l : j<0
  · rw [a.west r _ l,h.1,mount,mount,if_pos l,if_pos l]
  rw [mount,if_neg l]
  exact e.kept (o:=0) (k:=k) (by omega) j (by omega)

def Prepared (z : Row) (D : Data) (k : Nat) :=
  ∀n≤k,Is (atAge z n) D

theorem holds (a : Before z (feeder x p k) w) (r : 26*k≤w) (l : 50≤w)
    (h : Active x D) : Prepared z D k := by
  have e := prep a r
  have f := e.1.active l h
  intro n g
  exact (e.2.1.kept (by omega)).record (kept f n).2

def line (op : Op) (x : Row) (k t : Nat) := feeder x (op.loader (atAge x k) t) k

theorem reads (op : Op) (h : Pin x w k t v) (r : 26*k≤w) (a : Before z (line op x k t) w) :
    let b := z w ^^ v
    Read (atAge z k) op t b ∧ Active (mark (atAge z k) t) (op.out b) ∧
      (∀u<t,sense z k u=sense x k u) := by
  have e := prep a r
  obtain ⟨q,m⟩ := h _ e.1
  have f := fire op q
  rw [show run (atAge (mount x z) k) t (-1)=(z w ^^ v) by
    rw [←sense,m,mount,if_neg (by omega)]] at f
  dsimp only
  rw [e.2.2]
  refine ⟨f.1,f.2,?_⟩
  intro u l
  rw [sense,e.2.2,Op.loader,installX,reader,openEast q (by omega) (by omega),←q.2 u l]
  rfl

theorem delivered (g : Active x D) (w k : Nat) (op : Op) :
    ∃p J t v,50+26*k+w≤J ∧ J<26*k+t ∧
      t≤horizon (-1) (2^(50+26*k+w)) ∧
      ∀z, Before z p J → Prepared z D k ∧
        Read (atAge z k) op t (z J ^^ v) ∧
        Active (mark (atAge z k) t) (op.out (z J ^^ v)) ∧
        ∀u<t,sense z k u=sense p k u := by
  obtain ⟨y,J,t,v,h,l,f,e,o⟩ := arbitrary g w k
  refine ⟨line op y k t,J,t,v,l,f,e,?_⟩
  intro z a
  have m := reads op o (by omega) a
  have n := reads op o (by omega) (show Before (line op y k t) _ J from fun _ _=>rfl)
  exact ⟨holds a (by omega) (by omega) h,m.1,m.2.1,
    fun u s=>(m.2.2 _ s).trans (n.2.2 _ s).symm⟩

end Rule30.Coupler.Fresh
