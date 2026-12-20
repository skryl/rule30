import Rule30.RingReleaseArrayStore
import Rule30.BobbinRelayRecTime

/-!
Change any subset of the actual generated storage cells immediately
after any write. Every later scheduled update uses precisely the
changed values. This comparison does not reload any of the other
cells, even in the guards or the unexposed instruction fields.
-/
namespace Rule30.RingRelease.Array
open RingScan
open RingChoice (stripe)
open ForwardLoom.Bobbin.Relay
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n m j k l : Nat}

def site (n m k j : Nat) : Int := ↑(tick n m k)-↑(address n j)
def editRow (n m k : Nat) (u : Contents) (x : Row) : Row := fun i =>
  let t := tick n m k
  if i≤↑t then x i ^^ mask n m u (↑t-i).toNat else x i
def changeAt (n m k : Nat) (f : Fields) (u v : Contents) :=
  editRow n m k v (run (loadRow n m f u) (tick n m k))
def after (n m k l j : Nat) (f : Fields) (u v : Contents) :=
  run (changeAt n m k f u v) (tick n m l-tick n m k) (site n m l j)

theorem only (v : Contents) (x : Row) (i : Int) :
    editRow n m k v x i≠x i ↔ ∃j<m,v j=true ∧ i=site n m k j := by
  rw [editRow]
  by_cases h : i≤↑(tick n m k)
  · rw [if_pos h,show (x i ^^ mask n m v (↑(tick n m k)-i).toNat)≠x i ↔
      mask n m v (↑(tick n m k)-i).toNat=true by
       cases x i <;> cases mask n m v (↑(tick n m k)-i).toNat <;> decide,member]
    apply exists_congr
    intro j;apply and_congr_right';apply and_congr_right'
    unfold site;omega
  rw [if_neg h]
  exact iff_of_false (by simp) (by rintro ⟨j,_,_,r⟩;unfold site at r;omega)

theorem inFrame (f : Fields) (u v : Contents) (t : Nat) (i : Int) :
    run (changeAt n m k f u v) t (↑(tick n m k)+i)=
      run (row (flip n m v (atTime (initTape n m f u) (tick n m k)))) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,changeAt,editRow,row]
    by_cases h : i>0
    · rw [if_neg (by omega),if_pos h,loadRow]
      have a := Cascade.ahead _ 0 (blank (initTape n m f u)) (tick n m k) (-i) (by omega)
      rw [Cascade.frame,show (0:Int)+↑(tick n m k)- -i=↑(tick n m k)+i by omega] at a
      exact a
    rw [if_pos (by omega),if_neg h,flip,atTime,Cascade.frame,loadRow,
      show ↑(tick n m k)-(↑(tick n m k)+i)= -i by omega,
      show (0:Int)+↑(tick n m k)-↑(-i).toNat=↑(tick n m k)+i by omega]
  | succ t ih =>
    rw [run,run,step,step,←ih,←ih,←ih];congr 2 <;> omega

theorem physical (f : Fields) (u v : Contents) (a : j<m) (b : k<l) (r : l<n) :
    after n m k l j f u v=
      passes (flip n m v (passes (initTape n m f u) (delay k+1)))
        (delay l-delay k) (address n j) := by
  have p : 0<n := by omega
  have h := ordered m b r
  have d := room r
  have z := later b
  have e := positions p a
  let t := tick n m l-tick n m k
  let x := atTime (initTape n m f u) (tick n m k)
  have g := (Rec.elapsed (flip n m v x) (epoch n m k+1) (epoch n m l+1)
    (delay k+1) (delay l-delay k) (address n j) (by unfold epoch length;omega)
      (by unfold epoch;omega) (by unfold epoch length;omega)).2
  rw [show delay k+1+(delay l-delay k)=delay l+1 by omega] at g
  have q : after n m k l j f u v=atTime (flip n m v x) t (address n j) := by
    rw [after,site,show (↑(tick n m l):Int)-↑(address n j)=
      ↑(tick n m k)+((0:Int)+↑t-↑(address n j)) by unfold t;omega,inFrame];rfl
  refine (q.trans g).trans ?_
  apply Rec.equalPasses (d:=epoch n m k+1) _ _ _ (by unfold epoch length;omega)
  intro i hi
  rw [flip,flip]
  exact congrArg (fun y => y ^^ mask n m v i) (observe _ _ _ _ (by unfold epoch length;omega) hi)

theorem independent (f : Fields) (u v : Contents) (a : j<m) (b : k<l) (r : l<n) :
    after n m k l j f u v=(readCell (loadRow n m f u) n m l j ^^ v j) := by
  have p : 0<n := by omega
  have z := later b
  have d := room r
  have w := (fromStart f u p a (delay k+1) (by omega)).wall
  have w' : stripe (passes (initTape n m f u) (delay k+1))
      (beginAt n j (delay k+1)) (3*(size n-(delay k+1))) := by
    have g := fromStart f u p a (delay k+1) (by omega)
    intro i hi
    have y := (geometry p j).2
    rw [←g.equal _ (by omega) (by unfold beginAt;omega)]
    exact w i hi
  have s := ((relates v (by omega : delay k+1≤size n) p a w').advance
    (delay l-delay k) (by omega)).data
  rw [←passes_add,show delay k+1+(delay l-delay k)=delay l+1 by omega] at s
  rw [physical _ _ _ a b r,s,observed f u a r,(fromStart f u p a _ d).data,
    address,tap,portion f a _ d _ (target_lt p),read _ _ _ _ (by omega) r]

end Rule30.RingRelease.Array
