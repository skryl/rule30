import Rule30.MovingReelBallotLoss

/-!
Each halving of an even register restores the entire canonical row
for the new register. No power-of-two rank is supplied to the encoder.
-/
namespace Rule30.MovingReel.Ballot
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open DoubleRelay.Bobbin.Track (machine down halve thin thin_length thin_at)
open DoubleRelay.Bobbin.Weave (Machine)

variable {u : Word} {r h n : Nat}

theorem evenStream (r : Nat) (p : 0<u.length) (e : u.length%2=0) :
    stream u r=none::stream (thin u) r := by
  have m : (thin u).length=u.length/2 := by rw [thin_length];omega
  have b : u.length.log2=(thin u).length.log2+1 := by
    rw [m,Nat.log2,if_pos (by omega)]
  apply List.ext_getElem?
  intro i
  cases i with
  | zero =>
    rw [lookup (by omega),candidate,Nat.mod_two_eq_zero_iff_testBit_zero.mp e]
    rfl
  | succ i =>
    rw [List.getElem?_cons_succ]
    by_cases g : i< (thin u).length.log2+1
    · rw [lookup (by omega),lookup g,candidate,candidate,m,Nat.testBit_div_two,
        sample,sample,thin_at,address,address,Nat.pow_succ',Nat.mul_assoc]
    rw [List.getElem?_eq_none (by rw [stream,List.length_map,List.length_range];omega),
      List.getElem?_eq_none (by rw [stream,List.length_map,List.length_range];omega)]

theorem halveRow (P : Word) (r : Nat) (p : 0<u.length) (e : u.length%2=0) :
    (machine P).turn (false,u)=(false,thin u) ∧
    run (startAt u r) 143=startAt (thin u) r ∧ ∀k≤143,¬lit (run (startAt u r) k) := by
  rw [halve,e,startAt,evenStream _ p e]
  exact ⟨rfl,blank (clear _),fun _ w=>quietSlot false _ w⟩

theorem heads (P : Word) (r : Nat) (l : u.length=2^h*n) (p : 0<n) :
    ∃v,(machine P).state (false,u) h=(false,v) ∧ v.length=n ∧
      run (startAt u r) (143*h)=startAt v r ∧ ∀k<143*h,¬lit (run (startAt u r) k) := by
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
      run (startAt u r) (143*i)=startAt v r ∧ ∀t<143*i,¬lit (run (startAt u r) t) := by
  let n := 2^(h-i)*(2*(u.length/2^(h+1))+1)
  have l : u.length=2^i*n := by
    unfold n
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le k,
      Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,←e]
    exact (Nat.div_add_mod _ _).symm
  have p : 0<n := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨v,t,_,d⟩ := heads P r l p
  exact ⟨v,t,d⟩

theorem existsRank (p : 0<n) : ∃h,n%2^(h+1)=2^h := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n%2=1
    · exact ⟨0,e⟩
    obtain ⟨h,q⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨h+1,?_⟩
    rw [show n=n/2*2 by omega,Nat.pow_succ 2 (h+1),Nat.mul_mod_mul_right,q,←Nat.pow_succ]

end Rule30.MovingReel.Ballot
