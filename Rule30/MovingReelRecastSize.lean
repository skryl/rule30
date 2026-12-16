import Rule30.MovingReelRecastField

/-!
All candidate records together use at most n+3D slots for an n-bit
input with D length digits. The whole row is restored after each
even-length halving.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (thin thin_length thin_at machine halve)
open DoubleRelay.Bobbin.Weave (Machine)
open Rotor.Front.Pair.Compass.Queue.Flare (lit bit)

variable {u : Word} {i n h : Nat}

theorem initial (u : Word) : lane u 0=thin u := by
  apply List.ext_getElem?
  intro j
  rw [atLane,thin_at,Ballot.address,Nat.pow_zero,Nat.one_mul]

theorem stepLane (u : Word) (i : Nat) : lane u (i+1)=thin (lane u i) := by
  apply List.ext_getElem?
  intro j
  rw [atLane,thin_at,atLane,Ballot.address,Ballot.address,Nat.pow_succ,Nat.mul_assoc]

theorem size (r : Nat) (m : (lane u i).length=(n+1)/2) (k : Nat) :
    (pack u r i k).length≤n+3*k := by
  induction k generalizing i n with
  | zero => simp [pack]
  | succ k ih =>
    have e := ih (i:=i+1) (n:=(lane u i).length) (by rw [stepLane,thin_length])
    rw [pack,List.length_append,block]
    split
    · rw [List.length_cons,record,List.length_append,List.length_map,List.length_singleton]
      omega
    rw [List.length_singleton];omega

theorem budget (u : Word) (r : Nat) : (deck u r).length≤u.length+3*(u.length.log2+1) :=
  size r (by rw [initial,thin_length]) _

theorem exterior (u : Word) (r : Nat) (j : Int)
    (l : j< -40-4576*↑(u.length+3*(u.length.log2+1)) ∨ -40<j) :
    row u r j=bit (246+j) := by
  apply Ballot.exterior
  have q := budget u r
  unfold Ballot.start
  omega

theorem halveRow (P : Word) (r : Nat) (p : 0<u.length) (e : u.length%2=0) :
    (machine P).turn (false,u)=(false,thin u) ∧
    run (row u r) 143=row (thin u) r ∧ ∀k≤143,¬lit (run (row u r) k) := by
  rw [halve,e,row,cut _ p e]
  exact ⟨rfl,Ballot.blank (Ballot.clear _),fun _ w=>Ballot.quietSlot false _ w⟩

theorem turn (P : Word) (r : Nat) (l : u.length=2^h*n) (p : 0<n) :
    ∃v,(machine P).state (false,u) h=(false,v) ∧ v.length=n ∧
      run (row u r) (143*h)=row v r ∧ ∀k<143*h,¬lit (run (row u r) k) := by
  induction h generalizing u n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at l
    exact ⟨u,rfl,l,rfl,fun _ w=>by omega⟩
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at l
    obtain ⟨v,f,g,w,q⟩ := ih l (by omega)
    obtain ⟨a,b,d⟩ := halveRow P r (u:=v) (by omega) (by omega)
    rw [Machine.state,f,a,Nat.mul_succ]
    refine ⟨_,rfl,by rw [thin_length];omega,by rw [run_add,w,b],?_⟩
    intro k y
    by_cases z : k<143*h
    · exact q _ z
    rw [show k=143*h+(k-143*h) by omega,run_add,w]
    exact d _ (by omega)

theorem synchronized (P : Word) (r : Nat) (e : u.length%2^(h+1)=2^h) (i : Nat) (k : i≤h) :
    ∃v,(machine P).state (false,u) i=(false,v) ∧
      run (row u r) (143*i)=row v r ∧ ∀t<143*i,¬lit (run (row u r) t) := by
  let n := 2^(h-i)*(2*(u.length/2^(h+1))+1)
  have l : u.length=2^i*n := by
    unfold n
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le k,
      Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,←e]
    exact (Nat.div_add_mod _ _).symm
  have p : 0<n := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨v,t,_,d⟩ := turn P r l p
  exact ⟨v,t,d⟩

end Rule30.MovingReel.Recast
