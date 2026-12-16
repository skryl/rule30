import Rule30.DoubleRelayBobbinTrackLatchJitterAdjacentRun

/-! Keep only the low bits of the odd part of an accumulating interval.
Every further gap has larger valuation, so the shift can saturate. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Carry
open Interval (oddPart)
open Missing (valuation)
set_option Elab.async false

structure Record where
  distance : Fin 66
  half : Fin (2^62)

abbrev Memory := Option Record

def code : Memory → Fin (2^69)
  | none => ⟨0,by decide⟩
  | some x => ⟨1+x.distance.val+66*x.half.val,by omega⟩

theorem injective (x y : Memory) (h : code x=code y) : x=y := by
  have d := congrArg Fin.val h
  cases x <;> cases y <;> simp only [code] at d ⊢ <;> try omega
  rename_i a b
  have t : a.distance=b.distance := Fin.ext (by omega)
  have u : a.half=b.half := Fin.ext (by omega)
  cases a
  cases b
  cases t
  cases u
  rfl

def keep (p m : Nat) : Record :=
  ⟨⟨min p 65,by omega⟩,⟨m%2^62,Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

def odd (w : Record) := 2*w.half.val+1

def append (old new d : Nat) : Memory → Record
  | none => keep (new+2-valuation d) (oddPart d/2)
  | some x =>
    let p := x.distance.val + (new-old)
    let q := if p<65 then d/2^(new+2-p+1) else 0
    keep p (x.half.val+q)

def Holds (old : Nat) (x : Memory) (value : Nat) :=
  (x=none ∧ value=0) ∨
  ∃k m,k≤old+2 ∧ x=some (keep (old+2-k) m) ∧ value=2^k*(2*m+1)

variable {old new k d v : Nat} {x : Memory}

theorem join (l : k≤old+2) (g : old+3≤new) (b : 2^new∣d) (m : Nat) :
    append old new d (some (keep (old+2-k) m))=
      keep (new+2-k) (m+d/2^(k+1)) := by
  let p := min (old+2-k) 65+(new-old)
  have a : min p 65=min (new+2-k) 65 := by unfold p;omega
  have r : ((if p<65 then d/2^(new+2-p+1) else 0) : Nat)%2^62 =
      (d/2^(k+1))%2^62 := by
    split
    · have e : new+2-p+1=k+1 := by unfold p at *;omega
      rw [e]
    have z : 2^(k+1+62)∣d :=
      Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold p at *;omega)) b
    obtain ⟨j,y⟩ := z
    rw [y,Nat.pow_add,Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mul_mod_right]
  change keep p (m%2^62+(if p<65 then d/2^(new+2-p+1) else 0))=_
  unfold keep
  congr 1
  · exact Fin.ext a
  apply Fin.ext
  dsimp only
  rw [Nat.mod_add_mod,Nat.add_mod,r,←Nat.add_mod]

theorem extend (p : Holds old x v) (g : old+3≤new)
    (h : ∃t m,new≤t ∧ t≤new+2 ∧ d=2^t*(2*m+1)) :
    Holds new (some (append old new d x)) (v+d) := by
  obtain ⟨t,n,a,b,e⟩ := h
  right
  rcases p with ⟨rfl,rfl⟩ | ⟨k,m,l,rfl,rfl⟩
  · refine ⟨t,n,b,?_,by omega⟩
    rw [append,e,Interval.normalized _ _ (by omega),Missing.odd _ _ (by omega),
      show (2*n+1)/2=n by omega]
  have u : 2^new∣d := by rw [e];exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ a) _
  refine ⟨k,m+d/2^(k+1),by omega,congrArg some (join l g u m),?_⟩
  have t := Nat.mul_div_cancel' (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k+1≤new by omega)) u)
  rw [Nat.pow_succ,Nat.mul_assoc] at t
  rw [show 2*(m+d/2^(k+1))+1=2*m+1+2*(d/2^(k+1)) by omega,Nat.mul_add (2^k) _ (2*_)]
  rw [Nat.pow_succ _ k,t]

theorem residue {z : Record} (h : Holds old (some z) v) :
    oddPart (odd z)=oddPart v%2^63 := by
  obtain ⟨k,m,_,a,rfl⟩ := h.resolve_left (by simp)
  cases Option.some.inj a
  rw [Interval.normalized _ _ (by omega),odd,oddPart,valuation,if_pos (by right;omega),
    Nat.pow_zero,Nat.div_one]
  change 2*(m%2^62)+1=(2*m+1)%2^63
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Carry
